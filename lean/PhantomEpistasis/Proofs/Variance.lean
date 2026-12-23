-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

public noncomputable section

namespace PhantomEpistasis
open Finset Matrix

namespace Efficiency

/-- Coefficients of the dual contrast on the nine original cells. -/
@[expose] def weights (t a b : ℝ) (g : Cell) : ℝ :=
  !![2*a-t/2, -2*a, a+b-(1-t)/2;
     -2*a, 1, -2*b;
     a+b-(1-t)/2, -2*b, 2*b-t/2] g.1 g.2

theorem weights_eq (t a b : ℝ) (g : Cell) :
    (dual a b ᵥ* Lmat t) g = weights t a b g := by
  rw [← dotProduct_single_one (dual a b ᵥ* Lmat t) g, ← dotProduct_mulVec, contrast_action, dual_formula]
  rcases g with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [Wvec, W1, W2, W3, W4, W5, Pi.single_apply, weights] <;> ring

theorem prob_grid (p : Hap → ℝ) (g : Cell) :
    cellProb p g =
    !![p (0,0)^2, 2*p (0,0)*p (0,1), p (0,1)^2;
       2*p (0,0)*p (1,0), 2*(p (0,0)*p (1,1)+p (0,1)*p (1,0)), 2*p (0,1)*p (1,1);
       p (1,0)^2, 2*p (1,0)*p (1,1), p (1,1)^2] g.1 g.2 := by
  rcases g with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [cellProb, Fintype.sum_prod_type, Fin.sum_univ_two, geno, Fin.reduceFinMk] <;> ring

theorem variance_eq (p : Hap → ℝ) (a b : ℝ) :
    variance p a b = ∑ g, weights (theta p) a b g ^ 2 / cellProb p g := by
  unfold variance
  simp_rw [sigma_quadratic, weights_eq]

theorem variance_grid (p : Hap → ℝ) (a b : ℝ) :
    variance p a b =
      ((2*a - theta p/2)^2 / (p (0,0))^2 + (-2*a)^2 / (2*p (0,0)*p (0,1)) +
        (a+b-(1-theta p)/2)^2 / (p (0,1))^2) +
      ((-2*a)^2 / (2*p (0,0)*p (1,0)) + 1 / (2*(p (0,0)*p (1,1)+p (0,1)*p (1,0))) +
        (-2*b)^2 / (2*p (0,1)*p (1,1))) +
      ((a+b-(1-theta p)/2)^2 / (p (1,0))^2 + (-2*b)^2 / (2*p (1,0)*p (1,1)) +
        (2*b - theta p/2)^2 / (p (1,1))^2) := by
  rw [variance_eq]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, weights, prob_grid]
  ring

/-- Use inverse cell probabilities to lift a scaled dual contrast. -/
@[expose] def liftDual (p : Hap → ℝ) (a b c : ℝ) (g : Cell) : ℝ :=
  c * weights (theta p) a b g / cellProb p g

theorem lifted_cost {p : Hap → ℝ} (hp : InteriorSimplex p) (a b c : ℝ) :
    ∑ g, cellProb p g * liftDual p a b c g ^ 2 = c^2 * variance p a b := by
  rw [variance_eq, mul_sum]
  apply sum_congr rfl
  intro g _
  have h := cell_mass_pos hp g
  unfold liftDual
  field_simp

theorem lifted_dual (p : Hap → ℝ) (a b c : ℝ) :
    dual a b ⬝ᵥ Wvec (theta p) (liftDual p a b c) = c * variance p a b := by
  rw [← contrast_action, dotProduct_mulVec, variance_eq, mul_sum]
  unfold dotProduct
  apply sum_congr rfl
  intro g _
  rw [weights_eq, liftDual]
  ring

end Efficiency

end PhantomEpistasis
