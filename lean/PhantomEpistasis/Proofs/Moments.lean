-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Moments of a sum of independent centered variables and of the sum of their squares, up to order four -/

public noncomputable section

namespace PhantomEpistasis

open Finset MeasureTheory ProbabilityTheory

namespace Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `A` and `B` have the moments of the sum of `k` independent centered variables with variance `v` and fourth moment `m`, and of the sum of their squares. -/
structure Block (P : Measure Ω) (A B : Ω → ℝ) (k v m : ℝ) : Prop where
  lpA : MemLp A 4 P
  lpB : MemLp B 2 P
  a1 : ∫ o, A o ∂P = 0
  a2 : ∫ o, A o ^ 2 ∂P = k * v
  b1 : ∫ o, B o ∂P = k * v
  a4 : ∫ o, A o ^ 4 ∂P = k * m + 3 * k * (k - 1) * v ^ 2
  ba : ∫ o, B o * A o ^ 2 ∂P = k * m + k * (k - 1) * v ^ 2
  b2 : ∫ o, B o ^ 2 ∂P = k * m + k * (k - 1) * v ^ 2

theorem pow_integrable {X : Ω → ℝ} (h : MemLp X 4 P) {j : ℕ} (hj : j ≤ 4) : Integrable (fun o => X o ^ j) P := by
  have hle : MemLp X j P := h.mono_exponent (by exact_mod_cast hj)
  refine (hle.integrable_norm_pow').mono' (h.aestronglyMeasurable.pow j) (Filter.Eventually.of_forall fun o => ?_)
  rw [norm_pow]

theorem sq_memLp {X : Ω → ℝ} (h : MemLp X 4 P) : MemLp (fun o => X o ^ 2) 2 P := by
  refine (memLp_two_iff_integrable_sq (h.aestronglyMeasurable.pow 2)).mpr ?_
  refine (pow_integrable h le_rfl).congr (Filter.Eventually.of_forall fun o => ?_)
  change X o ^ 4 = (X o ^ 2) ^ 2
  ring

theorem add2 {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun o => f o + g o) P ∧ ∫ o, (f o + g o) ∂P = ∫ o, f o ∂P + ∫ o, g o ∂P :=
  ⟨hf.add hg, integral_add hf hg⟩

/-- One more independent variable. -/
theorem Block.step {A B z : Ω → ℝ} {k v m : ℝ} (hb : Block P A B k v m) (hi : IndepFun (fun o => (A o, B o)) z P) (hz : MemLp z 4 P)
    (z1 : ∫ o, z o ∂P = 0) (z2 : ∫ o, z o ^ 2 ∂P = v) (z4 : ∫ o, z o ^ 4 ∂P = m) : Block P (fun o => A o + z o) (fun o => B o + z o ^ 2) (k + 1) v m := by
  have mA := hb.lpA.aestronglyMeasurable
  have mB := hb.lpB.aestronglyMeasurable
  have mz := hz.aestronglyMeasurable
  have pr (f : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) (fi : Integrable (fun o => f (A o, B o)) P) (gi : Integrable (fun o => g (z o)) P) :
      Integrable (fun o => f (A o, B o) * g (z o)) P ∧ ∫ o, f (A o, B o) * g (z o) ∂P = (∫ o, f (A o, B o) ∂P) * ∫ o, g (z o) ∂P := by
    have hc : IndepFun (fun o => f (A o, B o)) (fun o => g (z o)) P := hi.comp hf hg
    exact ⟨hc.integrable_mul fi gi, hc.integral_fun_mul_eq_mul_integral fi.aestronglyMeasurable gi.aestronglyMeasurable⟩
  have iA (j : ℕ) (hj : j ≤ 4) := pow_integrable hb.lpA hj
  have iz (j : ℕ) (hj : j ≤ 4) := pow_integrable hz hj
  have iA1 : Integrable A P := by simpa using iA 1 (by norm_num)
  have iz1 : Integrable z P := by simpa using iz 1 (by norm_num)
  have iB : Integrable B P := hb.lpB.integrable one_le_two
  have iB2 : Integrable (fun o => B o ^ 2) P := hb.lpB.integrable_sq
  have iBA2 : Integrable (fun o => B o * A o ^ 2) P := hb.lpB.integrable_mul (sq_memLp hb.lpA)
  have lpA2 : MemLp A 2 P := hb.lpA.mono_exponent (by norm_num)
  have iBA : Integrable (fun o => B o * A o) P := hb.lpB.integrable_mul lpA2
  obtain ⟨jAz, eAz⟩ := pr (fun x => x.1) (fun x => x) (by fun_prop) (by fun_prop) iA1 iz1
  obtain ⟨jA3z, eA3z⟩ := pr (fun x => x.1 ^ 3) (fun x => x) (by fun_prop) (by fun_prop) (iA 3 (by norm_num)) iz1
  obtain ⟨jA2z2, eA2z2⟩ := pr (fun x => x.1 ^ 2) (fun x => x ^ 2) (by fun_prop) (by fun_prop) (iA 2 (by norm_num)) (iz 2 (by norm_num))
  obtain ⟨jAz3, eAz3⟩ := pr (fun x => x.1) (fun x => x ^ 3) (by fun_prop) (by fun_prop) iA1 (iz 3 (by norm_num))
  obtain ⟨jBAz, eBAz⟩ := pr (fun x => x.2 * x.1) (fun x => x) (by fun_prop) (by fun_prop) iBA iz1
  obtain ⟨jBz2, eBz2⟩ := pr (fun x => x.2) (fun x => x ^ 2) (by fun_prop) (by fun_prop) iB (iz 2 (by norm_num))
  simp only at jAz eAz jA3z eA3z jA2z2 eA2z2 jAz3 eAz3 jBAz eBAz jBz2 eBz2
  rw [z1, mul_zero] at eAz eA3z eBAz
  rw [hb.a2, z2] at eA2z2
  rw [hb.a1, zero_mul] at eAz3
  rw [hb.b1, z2] at eBz2
  refine ⟨hb.lpA.add hz, hb.lpB.add (sq_memLp hz), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_add iA1 iz1, hb.a1, z1, add_zero]
  · have e : (fun o => (A o + z o) ^ 2) = fun o => A o ^ 2 + 2 * (A o * z o) + z o ^ 2 := by funext o; ring
    obtain ⟨i1, s1⟩ := add2 (iA 2 (by norm_num)) (jAz.const_mul 2)
    obtain ⟨_, s2⟩ := add2 i1 (iz 2 (by norm_num))
    rw [e, s2, s1, integral_const_mul, eAz, hb.a2, z2]
    ring
  · rw [integral_add iB (iz 2 (by norm_num)), hb.b1, z2]
    ring
  · have e : (fun o => (A o + z o) ^ 4) = fun o => A o ^ 4 + 4 * (A o ^ 3 * z o) + 6 * (A o ^ 2 * z o ^ 2) + 4 * (A o * z o ^ 3) + z o ^ 4 := by funext o; ring
    obtain ⟨i1, s1⟩ := add2 (iA 4 le_rfl) (jA3z.const_mul 4)
    obtain ⟨i2, s2⟩ := add2 i1 (jA2z2.const_mul 6)
    obtain ⟨i3, s3⟩ := add2 i2 (jAz3.const_mul 4)
    obtain ⟨_, s4⟩ := add2 i3 (iz 4 le_rfl)
    rw [e, s4, s3, s2, s1, integral_const_mul, integral_const_mul, integral_const_mul, eA3z, eA2z2, eAz3, hb.a4, z4]
    ring
  · have e : (fun o => (B o + z o ^ 2) * (A o + z o) ^ 2) =
        fun o => B o * A o ^ 2 + 2 * (B o * A o * z o) + B o * z o ^ 2 + A o ^ 2 * z o ^ 2 + 2 * (A o * z o ^ 3) + z o ^ 4 := by funext o; ring
    obtain ⟨i1, s1⟩ := add2 iBA2 (jBAz.const_mul 2)
    obtain ⟨i2, s2⟩ := add2 i1 jBz2
    obtain ⟨i3, s3⟩ := add2 i2 jA2z2
    obtain ⟨i4, s4⟩ := add2 i3 (jAz3.const_mul 2)
    obtain ⟨_, s5⟩ := add2 i4 (iz 4 le_rfl)
    rw [e, s5, s4, s3, s2, s1, integral_const_mul, integral_const_mul, eBAz, eBz2, eA2z2, eAz3, hb.ba, z4]
    ring
  · have e : (fun o => (B o + z o ^ 2) ^ 2) = fun o => B o ^ 2 + 2 * (B o * z o ^ 2) + z o ^ 4 := by funext o; ring
    obtain ⟨i1, s1⟩ := add2 iB2 (jBz2.const_mul 2)
    obtain ⟨_, s2⟩ := add2 i1 (iz 4 le_rfl)
    rw [e, s2, s1, integral_const_mul, eBz2, hb.b2, z4]
    ring

theorem block_sum {ι : Type*} (z : ι → Ω → ℝ) (hz : iIndepFun z P) (hm : ∀ i, Measurable (z i)) (S : Finset ι) (v m : ℝ) (h4 : ∀ i ∈ S, MemLp (z i) 4 P)
    (h1 : ∀ i ∈ S, ∫ o, z i o ∂P = 0) (h2 : ∀ i ∈ S, ∫ o, z i o ^ 2 ∂P = v) (h3 : ∀ i ∈ S, ∫ o, z i o ^ 4 ∂P = m) :
    Block P (fun o => ∑ i ∈ S, z i o) (fun o => ∑ i ∈ S, z i o ^ 2) #S v m := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty, card_empty, Nat.cast_zero]
    constructor <;> simp
  | insert j S hj ih =>
    have hprev := ih (fun i hi => h4 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi)) (fun i hi => h2 i (mem_insert_of_mem hi))
      fun i hi => h3 i (mem_insert_of_mem hi)
    have hind : IndepFun (fun o => (∑ i ∈ S, z i o, ∑ i ∈ S, z i o ^ 2)) (z j) P := by
      have hψ : Measurable fun u : ({j} : Finset ι) → ℝ => u ⟨j, mem_singleton_self j⟩ := measurable_pi_apply _
      have h := (hz.indepFun_finset S {j} (disjoint_singleton_right.mpr hj) hm).comp (φ := fun u : S → ℝ => (∑ i, u i, ∑ i, u i ^ 2))
        (ψ := fun u : ({j} : Finset ι) → ℝ => u ⟨j, mem_singleton_self j⟩) (by fun_prop) hψ
      have e : (fun u : S → ℝ => (∑ i, u i, ∑ i, u i ^ 2)) ∘ (fun o (i : S) => z i o) = fun o => (∑ i ∈ S, z i o, ∑ i ∈ S, z i o ^ 2) := by
        funext o
        simp only [Function.comp_apply]
        rw [sum_coe_sort S fun i => z i o, sum_coe_sort S fun i => z i o ^ 2]
      rw [e] at h
      exact h
    have hs := hprev.step hind (h4 j (mem_insert_self j S)) (h1 j (mem_insert_self j S)) (h2 j (mem_insert_self j S)) (h3 j (mem_insert_self j S))
    have e1 : (fun o => ∑ i ∈ insert j S, z i o) = fun o => ∑ i ∈ S, z i o + z j o := by funext o; rw [sum_insert hj, add_comm]
    have e2 : (fun o => ∑ i ∈ insert j S, z i o ^ 2) = fun o => ∑ i ∈ S, z i o ^ 2 + z j o ^ 2 := by funext o; rw [sum_insert hj, add_comm]
    rw [e1, e2, card_insert_of_notMem hj]
    exact_mod_cast hs

/-- The sum of squared deviations `B - A²/k` of `k ≥ 1` variables: mean and second moment. -/
theorem Block.deviations {A B : Ω → ℝ} {k v m : ℝ} (hb : Block P A B k v m) (hk : k ≠ 0) :
    MemLp (fun o => B o - A o ^ 2 / k) 2 P ∧ ∫ o, (B o - A o ^ 2 / k) ∂P = (k - 1) * v ∧
      ∫ o, (B o - A o ^ 2 / k) ^ 2 ∂P = ((k - 1) * v) ^ 2 + 2 * (k - 1) * v ^ 2 + (k - 1) ^ 2 / k * (m - 3 * v ^ 2) := by
  have iA2 := pow_integrable hb.lpA (j := 2) (by norm_num)
  have iA4 := pow_integrable hb.lpA (j := 4) le_rfl
  have iBA2 : Integrable (fun o => B o * A o ^ 2) P := hb.lpB.integrable_mul (sq_memLp hb.lpA)
  have lpA2 : MemLp (fun o => A o ^ 2 / k) 2 P := by
    simp_rw [div_eq_mul_inv]
    exact (sq_memLp hb.lpA).mul_const _
  refine ⟨hb.lpB.sub lpA2, ?_, ?_⟩
  · rw [integral_sub (hb.lpB.integrable one_le_two) (lpA2.integrable one_le_two), integral_div, hb.a2, hb.b1]
    field_simp
  · have e : (fun o => (B o - A o ^ 2 / k) ^ 2) = fun o => B o ^ 2 - 2 / k * (B o * A o ^ 2) + 1 / k ^ 2 * A o ^ 4 := by funext o; field_simp; ring
    have i1 : Integrable (fun o => B o ^ 2 - 2 / k * (B o * A o ^ 2)) P := hb.lpB.integrable_sq.sub (iBA2.const_mul _)
    rw [e, integral_add i1 (iA4.const_mul _), integral_sub hb.lpB.integrable_sq (iBA2.const_mul _), integral_const_mul, integral_const_mul, hb.b2, hb.ba, hb.a4]
    field_simp
    ring

/-- The fourth central moment of a normal law is three times the square of its variance. The sum of two independent copies has the law of `√2` times one copy. -/
theorem normal_fourth (μ : ℝ) (v : NNReal) : ∫ x, (x - μ) ^ 4 ∂(gaussianReal μ v) = 3 * (v : ℝ) ^ 2 := by
  have hcenter : ∫ x, (x - μ) ^ 4 ∂(gaussianReal μ v) = ∫ x, x ^ 4 ∂(gaussianReal 0 v) := by
    have h := gaussianReal_map_sub_const (μ := μ) (v := v) μ
    rw [sub_self] at h
    rw [← h, integral_map (by fun_prop) (by fun_prop)]
  rw [hcenter]
  let z : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i y => y i
  let R : Measure (Fin 2 → ℝ) := Measure.pi fun _ => gaussianReal 0 v
  have hind : iIndepFun z R := iIndepFun_pi (X := fun _ (x : ℝ) => x) fun _ => measurable_id.aemeasurable
  have hlaw (i : Fin 2) : HasLaw (z i) (gaussianReal 0 v) R := ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ => gaussianReal 0 v) i).map_eq⟩
  have tr (i : Fin 2) (f : ℝ → ℝ) (hf : Measurable f) : ∫ y, f (z i y) ∂R = ∫ x, f x ∂(gaussianReal 0 v) := by
    rw [← (hlaw i).map_eq, integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]
  have h4 (i : Fin 2) : MemLp (z i) 4 R := (memLp_id_gaussianReal' 4 (by norm_num)).comp_measurePreserving (measurePreserving_eval (fun _ => gaussianReal 0 v) i)
  have hvar : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
    have h1 := variance_eq_sub (memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num))
    rw [variance_id_gaussianReal] at h1
    have h2 : ∫ x, id x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
    rw [h2] at h1
    simpa using h1.symm
  have hb := block_sum z hind (fun i => measurable_pi_apply i) univ v (∫ x, x ^ 4 ∂(gaussianReal 0 v)) (fun i _ => h4 i)
    (fun i _ => (tr i (fun x => x) measurable_id).trans integral_id_gaussianReal) (fun i _ => (tr i (fun x => x ^ 2) (by fun_prop)).trans hvar)
    fun i _ => tr i (fun x => x ^ 4) (by fun_prop)
  have hsum : R.map (fun y => ∑ i, z i y) = gaussianReal 0 (v + v) := by
    have h := gaussianReal_add_gaussianReal_of_indepFun (hind.indepFun (show (0 : Fin 2) ≠ 1 by decide)) (hlaw 0) (hlaw 1)
    rw [add_zero] at h
    rw [← h]
    congr 1
    funext y
    simp [Fin.sum_univ_two]
  have hscale : (gaussianReal 0 v).map (fun x => Real.sqrt 2 * x) = gaussianReal 0 (v + v) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
      ring
  have e1 : ∫ y, (∑ i, z i y) ^ 4 ∂R = ∫ x, x ^ 4 ∂(gaussianReal 0 (v + v)) := by
    rw [← hsum, integral_map (by fun_prop) (by fun_prop)]
  have e2 : ∫ x, x ^ 4 ∂(gaussianReal 0 (v + v)) = 4 * ∫ x, x ^ 4 ∂(gaussianReal 0 v) := by
    rw [← hscale, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only
    linear_combination (x ^ 4 * (Real.sqrt 2 ^ 2 + 2)) * hs
  have h := hb.a4
  rw [e1, e2] at h
  simp only [card_univ, Fintype.card_fin] at h
  push_cast at h
  linarith

end Moments

end PhantomEpistasis
