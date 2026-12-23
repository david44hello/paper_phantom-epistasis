-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Moments
public import PhantomEpistasis.Proofs.Estimator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Mean, variance and covariance of the sample variances, given the cell counts -/

public noncomputable section

namespace PhantomEpistasis

open Finset MeasureTheory ProbabilityTheory

namespace Sampling

variable {Q : Measure Obs} [IsProbabilityMeasure Q] {N : ℕ}

/-- The sample variance of cell `g` as a function of the trait values. -/
@[expose] def spread (g : Cell) (γ : Fin N → Cell) (y : Fin N → ℝ) : ℝ :=
  (∑ i with γ i = g, (y i - (∑ j with γ j = g, y j) / tally γ g) ^ 2) / ((tally γ g : ℝ) - 1)

omit [IsProbabilityMeasure Q] in
theorem sampleVar_eq (s : Fin N → Obs) (g : Cell) : sampleVar s g = spread g (genotypes s) (traits s) := rfl

/-- The sample variance in terms of the sums of the centered values and of their squares. -/
theorem spread_centered (g : Cell) (γ : Fin N → Cell) (hγ : (tally γ g : ℝ) ≠ 0) (c : ℝ) (y : Fin N → ℝ) :
    spread g γ y = (∑ i with γ i = g, (y i - c) ^ 2 - (∑ i with γ i = g, (y i - c)) ^ 2 / tally γ g) / ((tally γ g : ℝ) - 1) := by
  unfold spread
  congr 1
  have hcard : ∑ i with γ i = g, (1 : ℝ) = tally γ g := by simp [tally]
  have h1 : ∑ i with γ i = g, (y i - c) = ∑ i with γ i = g, y i - tally γ g * c := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; rfl
  generalize hY : ∑ i with γ i = g, y i = Y at h1 ⊢
  have h2 (b : ℝ) : ∑ i with γ i = g, (y i - b) ^ 2 = ∑ i with γ i = g, y i ^ 2 - 2 * b * Y + tally γ g * b ^ 2 := by
    simp_rw [sub_sq]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← hY, mul_sum]
    congr 2
    exact sum_congr rfl fun i _ => by ring
  rw [h2, h2, h1]
  field_simp
  ring

theorem spread_measurable (g : Cell) (γ : Fin N → Cell) : Measurable (spread g γ) := by
  unfold spread
  fun_prop

theorem spread_moments (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (hL4 : MemLp (fun o : Obs => o.2) 4 Q) (g : Cell) (γ : Fin N → Cell) :
    MemLp (spread g γ) 2 (cellsLaw Q γ) ∧ (2 ≤ tally γ g → ∫ y, spread g γ y ∂(cellsLaw Q γ) = popVar Q g ∧
      Var[spread g γ; cellsLaw Q γ] = 2 * popVar Q g ^ 2 / ((tally γ g : ℝ) - 1) + popExcess Q g / tally γ g) := by
  have hprob := fun i => cellLaw_probability hQ (γ i)
  have hall := cellsLaw_probability hQ γ
  by_cases h0 : tally γ g = 0
  · have hempty : ({i | γ i = g} : Finset (Fin N)) = ∅ := card_eq_zero.mp h0
    have e : spread g γ = fun _ => 0 := by
      funext y
      simp [spread, hempty]
    rw [e]
    exact ⟨memLp_const 0, fun h => by omega⟩
  have h0' : (tally γ g : ℝ) ≠ 0 := by exact_mod_cast h0
  let z : Fin N → (Fin N → ℝ) → ℝ := fun i y => y i - popMean Q g
  have hind : iIndepFun z (cellsLaw Q γ) := iIndepFun_pi (X := fun _ (x : ℝ) => x - popMean Q g) fun _ => (measurable_id.sub_const _).aemeasurable
  have tr (i : Fin N) (hi : γ i = g) (f : ℝ → ℝ) (hf : Measurable f) : ∫ y, f (y i) ∂(cellsLaw Q γ) = ∫ x, f x ∂(cellLaw Q g) := by
    have hmap := (measurePreserving_eval (fun i => cellLaw Q (γ i)) i).map_eq
    rw [← hi]
    conv_rhs => rw [← hmap]
    exact (integral_map (μ := Measure.pi fun i => cellLaw Q (γ i)) (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable).symm
  have hcell := cellLaw_probability hQ g
  have lp4 := cellLaw_memLp hQ hL4 g
  have lp2 : MemLp (fun v : ℝ => v) 2 (cellLaw Q g) := lp4.mono_exponent (by norm_num)
  have h4 (i : Fin N) (_ : i ∈ ({i | γ i = g} : Finset (Fin N))) : MemLp (z i) 4 (cellsLaw Q γ) :=
    ((cellLaw_memLp hQ hL4 (γ i)).comp_measurePreserving (measurePreserving_eval (fun i => cellLaw Q (γ i)) i)).sub (memLp_const _)
  have hb := Moments.block_sum z hind (fun i => (measurable_pi_apply i).sub_const _) {i | γ i = g} (popVar Q g) (popExcess Q g + 3 * popVar Q g ^ 2) h4
    (fun i hi => by
      rw [tr i (mem_filter.mp hi).2 (fun x => x - popMean Q g) (by fun_prop), integral_sub (lp2.integrable one_le_two) (integrable_const _)]
      simp [popMean])
    (fun i hi => by
      rw [tr i (mem_filter.mp hi).2 (fun x => (x - popMean Q g) ^ 2) (by fun_prop), popVar, variance_eq_integral lp2.aestronglyMeasurable.aemeasurable]
      rfl)
    (fun i hi => by
      rw [tr i (mem_filter.mp hi).2 (fun x => (x - popMean Q g) ^ 4) (by fun_prop), popExcess]
      ring)
  change Moments.Block _ _ _ (tally γ g : ℝ) _ _ at hb
  obtain ⟨d0, d1, d2⟩ := hb.deviations h0'
  have e : spread g γ = fun y => (∑ i with γ i = g, z i y ^ 2 - (∑ i with γ i = g, z i y) ^ 2 / tally γ g) / ((tally γ g : ℝ) - 1) := by
    funext y
    exact spread_centered g γ h0' (popMean Q g) y
  have hlp : MemLp (spread g γ) 2 (cellsLaw Q γ) := by
    rw [e]
    simp_rw [div_eq_mul_inv _ ((tally γ g : ℝ) - 1)]
    exact d0.mul_const _
  refine ⟨hlp, fun h2 => ?_⟩
  have h2' : (2 : ℝ) ≤ tally γ g := by exact_mod_cast h2
  have h1 : (tally γ g : ℝ) - 1 ≠ 0 := by linarith
  have hmean : ∫ y, spread g γ y ∂(cellsLaw Q γ) = popVar Q g := by
    rw [e, integral_div, d1]
    field_simp
  refine ⟨hmean, ?_⟩
  rw [variance_eq_sub hlp, hmean]
  have hsq : ∫ y, (spread g γ ^ 2) y ∂(cellsLaw Q γ) = (((tally γ g : ℝ) - 1) * popVar Q g) ^ 2 / ((tally γ g : ℝ) - 1) ^ 2 +
      (2 * ((tally γ g : ℝ) - 1) * popVar Q g ^ 2 + ((tally γ g : ℝ) - 1) ^ 2 / tally γ g * (popExcess Q g + 3 * popVar Q g ^ 2 - 3 * popVar Q g ^ 2)) /
        ((tally γ g : ℝ) - 1) ^ 2 := by
    rw [e]
    simp only [Pi.pow_apply, div_pow]
    rw [integral_div, d2]
    ring
  rw [hsq]
  field_simp
  ring

/-- Sample variances of different cells are independent given the genotypes. -/
theorem spread_indep (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (γ : Fin N → Cell) {g g' : Cell} (h : g ≠ g') : IndepFun (spread g γ) (spread g' γ) (cellsLaw Q γ) := by
  have hprob := fun i => cellLaw_probability hQ (γ i)
  have hind : iIndepFun (fun (i : Fin N) (y : Fin N → ℝ) => y i) (cellsLaw Q γ) := iIndepFun_pi (X := fun _ (x : ℝ) => x) fun _ => measurable_id.aemeasurable
  have hdisj : Disjoint ({i | γ i = g} : Finset (Fin N)) ({i | γ i = g'} : Finset (Fin N)) := by
    rw [disjoint_filter]
    exact fun i _ e e' => h (e.symm.trans e')
  have form (k : Cell) : (fun u : ({i | γ i = k} : Finset (Fin N)) → ℝ => (∑ i, (u i - (∑ j, u j) / tally γ k) ^ 2) / ((tally γ k : ℝ) - 1)) ∘
      (fun (y : Fin N → ℝ) (i : ({i | γ i = k} : Finset (Fin N))) => y i) = spread k γ := by
    funext y
    simp only [Function.comp_apply, spread]
    rw [sum_coe_sort _ fun j => y j, sum_coe_sort _ fun i => (y i - (∑ j with γ j = k, y j) / tally γ k) ^ 2]
  have h1 := (hind.indepFun_finset _ _ hdisj fun i => measurable_pi_apply i).comp
    (φ := fun u : ({i | γ i = g} : Finset (Fin N)) → ℝ => (∑ i, (u i - (∑ j, u j) / tally γ g) ^ 2) / ((tally γ g : ℝ) - 1))
    (ψ := fun u : ({i | γ i = g'} : Finset (Fin N)) → ℝ => (∑ i, (u i - (∑ j, u j) / tally γ g') ^ 2) / ((tally γ g' : ℝ) - 1)) (by fun_prop) (by fun_prop)
  rw [form g, form g'] at h1
  exact h1

/-- The combination `∑_g w_g s²_g` of the sample variances. -/
theorem spread_combination (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (hL4 : MemLp (fun o : Obs => o.2) 4 Q) (w : Cell → ℝ) (γ : Fin N → Cell) :
    MemLp (fun y => ∑ g, w g * spread g γ y) 2 (cellsLaw Q γ) ∧ ((∀ g, 2 ≤ tally γ g) → ∫ y, ∑ g, w g * spread g γ y ∂(cellsLaw Q γ) = ∑ g, w g * popVar Q g ∧
      Var[fun y => ∑ g, w g * spread g γ y; cellsLaw Q γ] =
        ∑ g, w g ^ 2 * (2 * popVar Q g ^ 2 / ((tally γ g : ℝ) - 1) + popExcess Q g / tally γ g)) := by
  have hall := cellsLaw_probability hQ γ
  have hlp (g : Cell) : MemLp (fun y => w g * spread g γ y) 2 (cellsLaw Q γ) := (spread_moments hQ hL4 g γ).1.const_mul _
  refine ⟨memLp_finsetSum _ fun g _ => hlp g, fun h2 => ⟨?_, ?_⟩⟩
  · rw [integral_finsetSum _ fun g _ => (hlp g).integrable one_le_two]
    refine sum_congr rfl fun g _ => ?_
    rw [integral_const_mul, ((spread_moments hQ hL4 g γ).2 (h2 g)).1]
  · have e : (fun y => ∑ g, w g * spread g γ y) = ∑ g, fun y => w g * spread g γ y := by
      funext y
      rw [Finset.sum_apply]
    rw [e, IndepFun.variance_sum (fun g _ => hlp g) fun g _ g' _ hne =>
      (spread_indep hQ γ hne).comp (φ := fun x => w g * x) (ψ := fun x => w g' * x) (by fun_prop) (by fun_prop)]
    refine sum_congr rfl fun g _ => ?_
    rw [variance_const_mul, ((spread_moments hQ hL4 g γ).2 (h2 g)).2]

/-- The same given the counts, with weights that may depend on the counts. -/
theorem variances_given_counts (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (hL4 : MemLp (fun o : Obs => o.2) 4 Q) (n : Cell → ℕ) (hn : ∀ g, 2 ≤ n g)
    (hN : ∑ g, n g = N) (w : (Cell → ℕ) → Cell → ℝ) :
    MemLp (fun s => ∑ g, w (count s) g * sampleVar s g) 2 (sampleLaw Q N)[|countsAre N n] ∧
      ∫ s, ∑ g, w (count s) g * sampleVar s g ∂(sampleLaw Q N)[|countsAre N n] = ∑ g, w n g * popVar Q g ∧
      Var[fun s => ∑ g, w (count s) g * sampleVar s g; (sampleLaw Q N)[|countsAre N n]] =
        ∑ g, w n g ^ 2 * (2 * popVar Q g ^ 2 / ((n g : ℝ) - 1) + popExcess Q g / n g) := by
  have hΓ := countsAre_ne_zero hQ n hN
  rw [countsAre_eq]
  have hlp := fun γ : Fin N → Cell => (spread_combination hQ hL4 (w (tally γ)) γ).1
  have pos {γ : Fin N → Cell} (hγ : γ ∈ {γ | tally γ = n}) (g : Cell) : 2 ≤ tally γ g := by
    rw [show tally γ = n from hγ]
    exact hn g
  refine ⟨(total hQ {γ | tally γ = n} hΓ (fun γ y => ∑ g, w (tally γ) g * spread g γ y) hlp).1, ?_⟩
  exact constant_moments hQ {γ | tally γ = n} hΓ (fun γ y => ∑ g, w (tally γ) g * spread g γ y) hlp _ _
    (fun γ hγ => by rw [((spread_combination hQ hL4 _ γ).2 (pos hγ)).1, show tally γ = n from hγ])
    (fun γ hγ => by rw [((spread_combination hQ hL4 _ γ).2 (pos hγ)).2, show tally γ = n from hγ])

end Sampling

open Sampling

theorem thm5B_sample_variance_proof (Q : Measure Obs) [IsProbabilityMeasure Q] (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (hL4 : MemLp (fun o : Obs => o.2) 4 Q)
    (N : ℕ) (n : Cell → ℕ) (hn : ∀ g, 2 ≤ n g) (hN : ∑ g, n g = N) (g : Cell) :
    ∫ s, sampleVar s g ∂(sampleLaw Q N)[|countsAre N n] = popVar Q g ∧
      Var[fun s => sampleVar s g; (sampleLaw Q N)[|countsAre N n]] = 2 * popVar Q g ^ 2 / ((n g : ℝ) - 1) + popExcess Q g / n g ∧
      ∀ g', g' ≠ g → cov[fun s => sampleVar s g, fun s => sampleVar s g'; (sampleLaw Q N)[|countsAre N n]] = 0 := by
  have hP := conditional_probability (countsAre_ne_zero hQ n hN)
  rw [← countsAre_eq] at hP
  have one (k : Cell) := variances_given_counts hQ hL4 n hn hN fun _ => Pi.single k 1
  have e (k : Cell) : (fun s : Fin N → Obs => ∑ g, (Pi.single k 1 : Cell → ℝ) g * sampleVar s g) = fun s => sampleVar s k := by
    funext s
    simp [Pi.single_apply]
  simp only [e] at one
  have value (k : Cell) : MemLp (fun s => sampleVar s k) 2 (sampleLaw Q N)[|countsAre N n] ∧ ∫ s, sampleVar s k ∂(sampleLaw Q N)[|countsAre N n] = popVar Q k ∧
      Var[fun s => sampleVar s k; (sampleLaw Q N)[|countsAre N n]] = 2 * popVar Q k ^ 2 / ((n k : ℝ) - 1) + popExcess Q k / n k := by
    refine ⟨(one k).1, (one k).2.1.trans (by simp [Pi.single_apply]), (one k).2.2.trans (by simp [Pi.single_apply])⟩
  refine ⟨(value g).2.1, (value g).2.2, fun g' hne => ?_⟩
  have both := (variances_given_counts hQ hL4 n hn hN fun _ k => (Pi.single g 1 : Cell → ℝ) k + (Pi.single g' 1 : Cell → ℝ) k).2.2
  have e2 : (fun s : Fin N → Obs => ∑ k, ((Pi.single g 1 : Cell → ℝ) k + (Pi.single g' 1 : Cell → ℝ) k) * sampleVar s k) = fun s => sampleVar s g + sampleVar s g' := by
    funext s
    simp [add_mul, sum_add_distrib, Pi.single_apply]
  have sq (k : Cell) : ((Pi.single g 1 : Cell → ℝ) k + (Pi.single g' 1 : Cell → ℝ) k) ^ 2 = (Pi.single g 1 : Cell → ℝ) k + (Pi.single g' 1 : Cell → ℝ) k := by
    by_cases h1 : k = g
    · subst h1
      simp [Pi.single_eq_of_ne hne.symm]
    · simp [Pi.single_eq_of_ne h1, Pi.single_apply]
  simp_rw [e2, sq] at both
  rw [variance_fun_add (value g).1 (value g').1, (value g).2.2, (value g').2.2] at both
  simp only [add_mul, sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at both
  linarith

theorem thm5B_normal_cell_proof (Q : Measure Obs) [IsProbabilityMeasure Q] (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (hL4 : MemLp (fun o : Obs => o.2) 4 Q) (N : ℕ)
    (n : Cell → ℕ) (hn : ∀ g, 2 ≤ n g) (hN : ∑ g, n g = N) (g : Cell) (m : ℝ) (v : NNReal) (hnormal : cellLaw Q g = gaussianReal m v) :
    popExcess Q g = 0 ∧ Var[fun s => sampleVar s g; (sampleLaw Q N)[|countsAre N n]] = 2 * popVar Q g ^ 2 / ((n g : ℝ) - 1) := by
  have h0 : popExcess Q g = 0 := by
    have hm : popMean Q g = m := by rw [popMean, hnormal]; exact integral_id_gaussianReal
    have hv : popVar Q g = v := by rw [popVar, hnormal]; exact variance_fun_id_gaussianReal
    rw [popExcess, hm, hv, hnormal, Moments.normal_fourth, sub_self]
  refine ⟨h0, ?_⟩
  rw [(thm5B_sample_variance_proof Q hQ hL4 N n hn hN g).2.1, h0, zero_div, add_zero]

end PhantomEpistasis
