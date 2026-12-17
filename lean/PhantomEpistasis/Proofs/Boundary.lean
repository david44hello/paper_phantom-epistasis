-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Order.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp

public noncomputable section

namespace PhantomEpistasis
open Finset Matrix

namespace Efficiency
open Filter Topology

/-- The path through the interior. -/
@[expose] def face (e : ℝ) := hapVec (1/2-e) (1/4) (1/4) e

@[expose] def rate (e : ℝ) : ℝ := (1/2-e) / ((1/2-e)*e + 1/16)

theorem face_interior (e : ℝ) (he : 0 < e) (he' : e < 1/8) :
    InteriorSimplex (face e) := by
  constructor
  · rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [face, hapVec] <;> linarith
  · simp [face, hapVec, Fintype.sum_prod_type, Fin.sum_univ_two]
    ring

theorem face_theta (e : ℝ) : theta (face e) = e * rate e := by
  norm_num [theta, face, hapVec, rate]
  ring

/-- A sum-of-squares certificate for the dual on the three-haplotype approach.
Here e = u². The coefficient of the rarest corner will be of order u³. -/
theorem face_support_aux (u R : ℝ) (hu : 0 ≤ u) (hR : 0 ≤ R) :
    Supports (u^2*R) (1 + (u^2 + u)*R/4) (u^2 * ((1+u)*R/4)) := by
  intro x y z v
  apply sub_nonneg.mp
  have h : 0 ≤ (2*x-y-z)^2 + u^2*R*(y-z)^2 +
      R*u/2 * (((x-y) - u*(y-v))^2 + ((x-z) - u*(z-v))^2) := by positivity
  exact h.trans_eq (by ring)

@[expose] def topCoeff (e : ℝ) : ℝ := 1 + (e + Real.sqrt e)*rate e/4
@[expose] def lowCoeff (e : ℝ) : ℝ := (1+Real.sqrt e)*rate e/4

theorem face_support (e : ℝ) (he : 0 < e) (he' : e < 1/8) :
    Supports (theta (face e)) (topCoeff e) (e * lowCoeff e) := by
  have hR : 0 ≤ rate e := by
    have h : 0 < 1/2-e := by linarith
    unfold rate
    positivity
  simpa only [face_theta, topCoeff, lowCoeff, Real.sq_sqrt he.le] using
    face_support_aux (Real.sqrt e) (rate e) (Real.sqrt_nonneg e) hR

/-- Continuous expression after cancelling the small edge and corner probabilities. -/
@[expose] def normalizedVar (e a b : ℝ) : ℝ :=
  (2*a-e*rate e/2)^2 / (1/2-e)^2 +
  2*((-2*a)^2 / (2*(1/2-e)*(1/4))) +
  2*((a+e*b-(1-e*rate e)/2)^2 / (1/4)^2) +
  1 / (2*((1/2-e)*e + 1/16)) + 4*e*(-2*b)^2 + (2*b-rate e/2)^2

theorem face_var (e a b : ℝ) (he : 0 < e) :
    variance (face e) a (e*b) = normalizedVar e a b := by
  have hc : (2*(e*b) - e*rate e/2)^2 / e^2 = (2*b-rate e/2)^2 := by
    field_simp
  have hd : (-2*(e*b))^2 / (2*(1/4)*e) = 2*e*(-2*b)^2 := by
    field_simp
    ring
  rw [variance_grid, face_theta]
  simp only [face, hapVec, Prod.mk.injEq, and_self, and_true, Fin.reduceEq,
    and_false, ↓reduceIte]
  rw [hc, hd]
  unfold normalizedVar
  ring

theorem var_cont (a b : ℝ → ℝ) (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) :
    ContinuousAt (fun e => normalizedVar e (a e) (b e)) 0 := by
  unfold normalizedVar rate
  fun_prop (disch := norm_num)

theorem face_limit : Tendsto (fun e => Squad (face e)) (𝓝[>] 0) (𝓝 (1/64)) := by
  have hr : ContinuousAt rate 0 := by unfold rate; fun_prop (disch := norm_num)
  have ha : ContinuousAt topCoeff 0 := by unfold topCoeff; fun_prop
  have hb : ContinuousAt lowCoeff 0 := by unfold lowCoeff; fun_prop
  have hc := var_cont topCoeff lowCoeff ha hb
  have hd := var_cont (fun _ => 0) (fun _ => 0) continuousAt_const continuousAt_const
  let lower := fun e : ℝ => min
    ((1-2*(e * rate e))^2 / normalizedVar e (topCoeff e) (lowCoeff e))
    ((1-2*(e * rate e))^2 / normalizedVar e 0 0)
  have hcont : ContinuousAt lower 0 := by
    have hn : ContinuousAt (fun e => (1-2*(e*rate e))^2) 0 := by fun_prop
    exact (hn.div hc (by norm_num [normalizedVar, topCoeff, lowCoeff, rate])).min
      (hn.div hd (by norm_num [normalizedVar, rate]))
  have hl : Tendsto lower (𝓝[>] 0) (𝓝 (1/64)) := by
    rw [← show lower 0 = 1/64 by norm_num [lower, normalizedVar, topCoeff, lowCoeff, rate]]
    exact hcont.continuousWithinAt
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < 1/8 :=
    by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8))] with e h h'
      exact ⟨h, h'⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [he] with e h
    have H := dual_bound (face_interior e h.1 h.2) (face_support e h.1 h.2)
    have hz : variance (face e) 0 0 = normalizedVar e 0 0 := by
      simpa only [mul_zero] using face_var e 0 0 h.1
    rw [face_var e _ _ h.1, hz, face_theta] at H
    exact H
  · filter_upwards [he] with e h
    have H := thm5B_Squad_global_proof _ (face_interior e h.1 h.2)
    exact H.1.trans H.2

end Efficiency

open Filter Topology Efficiency in
theorem thm5B_Squad_sup_proof :
    IsLUB (Squad '' {p | InteriorSimplex p}) (1 / 64) ∧
    Filter.Tendsto (fun ε : ℝ => Squad (hapVec (1 / 2 - ε) (1 / 4) (1 / 4) ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 64)) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 8 → InteriorSimplex (hapVec (1 / 2 - ε) (1 / 4) (1 / 4) ε)) ∧
      (1 / 4 : ℝ) / (1 / 64) = 16 := by
  refine ⟨⟨?_, ?_⟩, face_limit, face_interior, by norm_num⟩
  · rintro _ ⟨p, hp, rfl⟩
    have H := thm5B_Squad_global_proof p hp
    exact H.1.trans H.2
  · intro b hb
    apply le_of_tendsto face_limit
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8))] with e h h'
    exact hb ⟨face e, face_interior e h h', rfl⟩

end PhantomEpistasis
