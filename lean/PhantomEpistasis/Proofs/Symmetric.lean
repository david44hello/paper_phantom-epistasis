-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
public import PhantomEpistasis.Proofs.AdditivePower

public noncomputable section

namespace PhantomEpistasis
open Finset Matrix

namespace Efficiency

theorem slice_theta (r : ℝ) :
    theta (symP r) = (1+r)^2 / (2*(1+r^2)) := by
  have h : (1+r)/4 * ((1+r)/4) + (1-r)/4 * ((1-r)/4) = (1+r^2)/8 := by ring
  simp only [theta, symP, Prod.mk.injEq, and_self, and_true, Fin.reduceEq, and_false,
    true_or, or_true, or_self, ↓reduceIte]
  rw [h]
  field_simp
  ring

/-- The fifth coordinate alone and the supporting contrast have explicit variances. -/
theorem slice_variances (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    variance (symP r) 0 0 = 8 / (1+r^2) ∧
    variance (symP r) (theta (symP r)/2) (theta (symP r)/2) =
      16*(5*r^2+2*r+1) / ((1-r)^2 * (1+r^2)^2) := by
  have hm : 0 < 1-r := by linarith
  have hc : 0 < (1+r)/4 * ((1+r)/4) + (1-r)/4 * ((1-r)/4) := by positivity
  rw [variance_grid, variance_grid, slice_theta]
  simp only [symP, Prod.mk.injEq, and_self, and_true, Fin.reduceEq, and_false,
    true_or, or_true, or_self, ↓reduceIte]
  constructor <;> field_simp <;> ring

theorem slice_edges (r : ℝ) (hsym : InteriorSimplex (symP r)) (t c : ℝ) (ht : 1/2 ≤ t) (hc : c ≤ 0) (x : Cell → ℝ)
    (hx : x = liftDual (symP r) (t/2) (t/2) c) (he : theta (symP r) = t) :
    0 ≤ W1 x ∧ W2 x = W1 x ∧ W3 x = W1 x ∧ W4 x = W1 x := by
  have hx0 : x (0,0) = x (2,2) ∧ x (0,2) = x (2,0) ∧
      x (0,1) = x (1,0) ∧ x (0,1) = x (1,2) ∧ x (0,1) = x (2,1) := by
    simp [hx, liftDual, he, weights, prob_grid, symP, mul_comm, mul_left_comm]
  obtain ⟨h0,h2,h01,h12,h21⟩ := hx0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hn0 : x (0,0) ≤ 0 := by
      rw [hx, liftDual, he]
      apply div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc _)
      · simp [prob_grid]
        exact sq_nonneg _
      · norm_num [weights]
        linarith
    have hn2 : x (0,2) ≤ 0 := by
      rw [hx, liftDual, he]
      apply div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc _)
      · simp [prob_grid]
        exact sq_nonneg _
      · norm_num [weights]
        linarith
    have hep : 0 ≤ x (0,1) := by
      rw [hx, liftDual, he]
      apply div_nonneg (mul_nonneg_of_nonpos_of_nonpos hc _)
      · exact (cell_mass_pos hsym _).le
      · norm_num [weights]
        linarith
    unfold W1
    linarith
  · unfold W2 W1
    rw [h2, h01]
  · unfold W3 W1
    linarith
  · unfold W4 W1
    linarith

/-- The lifted dual is optimal. Its four equal nonnegative edge residuals determine
a point on the negative ray, and equality of the dual functionals fixes the last coordinate. -/
theorem slice_lift_feasible {r : ℝ} (hp : InteriorSimplex (symP r))
    (t c : ℝ) (he : theta (symP r) = t) (ht : 1/2 ≤ t)
    (hc : c ≤ 0) (hc' : c * variance (symP r) (t/2) (t/2) = 1-2*t) :
    vEpi t - Wvec t (liftDual (symP r) (t/2) (t/2) c) ∈ Kquad t := by
  let x := liftDual (symP r) (t/2) (t/2) c
  obtain ⟨h1,h2,h3,h4⟩ := slice_edges r hp t c ht hc x rfl he
  have hy := lifted_dual (symP r) (t/2) (t/2) c
  rw [he, hc', dual_formula] at hy
  change W5 t x - t/2 * (W1 x + W2 x) - t/2 * (W3 x + W4 x) = 1-2*t at hy
  rw [h2, h3, h4] at hy
  have hh : -(vEpi t - Wvec t x) = ![2*W1 x/2, 2*W1 x/2, 2*W1 x/2, 2*W1 x/2, 2*W1 x*t] := by
    funext i
    fin_cases i <;> simp [vEpi, Wvec] <;> linarith
  right
  change -(vEpi t - Wvec t x) ∈ KquadPlus t
  rw [hh]
  exact (feasible_ray t _ (by positivity)).2

theorem slice_exact {r : ℝ} (hp : InteriorSimplex (symP r))
    (t : ℝ) (he : theta (symP r) = t) (ht : 1/2 ≤ t)
    (hv : variance (symP r) 0 0 ≤ variance (symP r) (t/2) (t/2)) :
    Squad (symP r) = (1-2*t)^2 / variance (symP r) (t/2) (t/2) := by
  have hpos := variance_pos hp (t/2) (t/2)
  apply le_antisymm
  · let c := (1-2*t) / variance (symP r) (t/2) (t/2)
    have hc : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    have hw := slice_lift_feasible hp t c he ht hc (div_mul_cancel₀ _ hpos.ne')
    rw [← he] at hw
    have H := squad_le_lift hp hw (liftDual (symP r) (theta (symP r)/2)
      (theta (symP r)/2) c) (sub_sub_cancel _ _).symm
    rw [he, lifted_cost hp] at H
    exact H.trans_eq (by unfold c; field_simp)
  · have h := dual_bound hp (supports_euler (theta (symP r)) t he.le (by linarith))
    rw [he, min_eq_left (div_le_div_of_nonneg_left (sq_nonneg _) (variance_pos hp _ _) hv)] at h
    exact h

end Efficiency

open Efficiency in
theorem thm5B_Squad_slice_proof (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Squad (symP r) = r ^ 2 * (1 - r) ^ 2 / (4 * (5 * r ^ 2 + 2 * r + 1)) ∧ Squad (symP 0) = 0 := by
  have hp := (thm5B_SW5_slice_proof r (by linarith) hr1).1
  have ht : 1/2 ≤ theta (symP r) := by
    rw [slice_theta, le_div_iff₀ (by positivity)]
    nlinarith
  have hm : 0 < 1-r := by linarith
  obtain ⟨hv0, hv⟩ := slice_variances r hr0 hr1
  have hvle : variance (symP r) 0 0 ≤ variance (symP r) (theta (symP r)/2)
      (theta (symP r)/2) := by
    rw [hv0, hv]
    have h1 : (1-r)^2 ≤ 1 := by nlinarith
    have h2 : (1-r)^2 * (1+r^2) ≤ 1 * (1+r^2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    field_simp
    nlinarith
  constructor
  · rw [slice_exact hp _ rfl ht hvle, hv, slice_theta]
    field_simp
    ring
  · have hp0 := (thm5B_SW5_slice_proof 0 (by norm_num) (by norm_num)).1
    have h := (thm5B_Squad_global_proof _ hp0).1
    norm_num [slice_theta] at h
    exact le_antisymm h (squad_nonneg hp0)

end PhantomEpistasis
