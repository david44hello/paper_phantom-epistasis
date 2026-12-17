-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs.Cone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! # The weighted projection bound for the five contrasts -/
public noncomputable section

namespace PhantomEpistasis
open Finset Matrix

theorem cell_mass_one {p : Hap → ℝ} (hp : InteriorSimplex p) :
    ∑ g, cellProb p g = 1 := by
  unfold cellProb
  rw [sum_comm]
  simp_rw [show ∀ h : Hap, (∑ g : Cell, ∑ k : Hap, if geno h k = g then p h * p k else 0)
      = p h from fun h => by
        rw [sum_comm]
        simp [← mul_sum, hp.2]]
  exact hp.2

theorem cell_mass_pos {p : Hap → ℝ} (hp : InteriorSimplex p) (g : Cell) :
    0 < cellProb p g := by
  have covers : ∀ c : Cell, ∃ a b : Hap, geno a b = c := by decide
  obtain ⟨a,b,hab⟩ := covers g
  have nn : ∀ h k, 0 ≤ if geno h k = g then p h * p k else 0 :=
    fun h k => ite_nonneg (mul_pos (hp.1 h) (hp.1 k)).le le_rfl
  refine sum_pos' (fun h _ => sum_nonneg fun k _ => nn h k) ⟨a, mem_univ _, ?_⟩
  refine sum_pos' (fun k _ => nn a k) ⟨b, mem_univ _, ?_⟩
  simp only [hab, ↓reduceIte]
  exact mul_pos (hp.1 a) (hp.1 b)

theorem contrast_action (t : ℝ) (x : Cell → ℝ) :
    Lmat t *ᵥ x = Wvec t x := LinearMap.toMatrix'_mulVec (Lmap t) x

/-- The four edge coordinates and the central coordinate give a right inverse. -/
theorem contrast_onto (t : ℝ) : Function.Surjective (Lmat t).mulVec := by
  intro v
  let r : Cell → ℝ := fun g => !![0, v 0 / 2, 0; v 1 / 2, v 4, v 2 / 2; 0, v 3 / 2, 0] g.1 g.2
  refine ⟨r, ?_⟩
  rw [contrast_action]
  funext i
  fin_cases i <;> simp [Wvec, W1, W2, W3, W4, W5, r] <;> ring

theorem contrast_dual_injective (t : ℝ) : Function.Injective (Lmat t).vecMul := by
  intro u v h
  funext i
  obtain ⟨x, hx⟩ := contrast_onto t (Pi.single i 1)
  have hx' := congrArg (fun w => w ⬝ᵥ x) h
  change (u ᵥ* Lmat t) ⬝ᵥ x = (v ᵥ* Lmat t) ⬝ᵥ x at hx'
  rwa [← dotProduct_mulVec, ← dotProduct_mulVec, hx, dotProduct_single_one,
    dotProduct_single_one] at hx'

theorem sigma_positive {p : Hap → ℝ} (hp : InteriorSimplex p) : (SigmaW p).PosDef := by
  have hD : (diagonal (fun g => (cellProb p g)⁻¹)).PosDef :=
    PosDef.diagonal fun g => inv_pos.mpr (cell_mass_pos hp g)
  simpa only [SigmaW, conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same
    (contrast_dual_injective (theta p))

theorem inv_cost_nonneg {p : Hap → ℝ} (hp : InteriorSimplex p) (r : Fin 5 → ℝ) :
    0 ≤ r ⬝ᵥ ((SigmaW p)⁻¹ *ᵥ r) := by
  simpa using (sigma_positive hp).inv.posSemidef.dotProduct_mulVec_nonneg r

theorem sigma_inverse_apply {p : Hap → ℝ} (hp : InteriorSimplex p) (r : Fin 5 → ℝ) :
    SigmaW p *ᵥ ((SigmaW p)⁻¹ *ᵥ r) = r := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
    (sigma_positive hp).isUnit), one_mulVec]

theorem sigma_quadratic (p : Hap → ℝ) (u : Fin 5 → ℝ) :
    u ⬝ᵥ (SigmaW p *ᵥ u) = ∑ g, (u ᵥ* Lmat (theta p)) g ^ 2 / cellProb p g := by
  rw [SigmaW, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec]
  unfold dotProduct
  apply sum_congr rfl
  intro g _
  rw [mulVec_diagonal, div_eq_mul_inv]
  ring

/-- A dual contrast gives a lower bound on every residual cost. -/
theorem contrast_lower {p : Hap → ℝ} (hp : InteriorSimplex p) (r u : Fin 5 → ℝ) :
    (u ⬝ᵥ r) ^ 2 ≤ (u ⬝ᵥ (SigmaW p *ᵥ u)) * (r ⬝ᵥ ((SigmaW p)⁻¹ *ᵥ r)) := by
  have h := (sigma_positive hp).star_dotProduct_mulVec_mul_le u ((SigmaW p)⁻¹ *ᵥ r)
  simpa only [star_trivial, sigma_inverse_apply hp, sq, dotProduct_comm
    ((SigmaW p)⁻¹ *ᵥ r) r] using h

/-- A lift of a residual vector gives an upper bound on its inverse-covariance norm. -/
theorem contrast_upper {p : Hap → ℝ} (hp : InteriorSimplex p) (r : Fin 5 → ℝ) (x : Cell → ℝ)
    (hx : Wvec (theta p) x = r) :
    r ⬝ᵥ ((SigmaW p)⁻¹ *ᵥ r) ≤ ∑ g, cellProb p g * (x g) ^ 2 := by
  let u := (SigmaW p)⁻¹ *ᵥ r
  let a := u ᵥ* Lmat (theta p)
  have hsum : ∑ g, (2 * (a g * x g) - a g ^ 2 / cellProb p g) ≤
      ∑ g, cellProb p g * (x g) ^ 2 := by
    apply sum_le_sum
    intro g _
    have hpos := cell_mass_pos hp g
    rw [sub_le_comm, le_div_iff₀ hpos]
    nlinarith only [sq_nonneg (a g - cellProb p g * x g)]
  have hax : a ⬝ᵥ x = u ⬝ᵥ r := by
    change (u ᵥ* Lmat (theta p)) ⬝ᵥ x = _
    rw [← dotProduct_mulVec, contrast_action, hx]
  rw [sum_sub_distrib, ← mul_sum] at hsum
  change 2 * (a ⬝ᵥ x) - (∑ g, (u ᵥ* Lmat (theta p)) g ^ 2 / cellProb p g) ≤ _ at hsum
  have hu : SigmaW p *ᵥ u = r := sigma_inverse_apply hp r
  rw [hax, ← sigma_quadratic, hu] at hsum
  rw [dotProduct_comm]
  change u ⬝ᵥ r ≤ _
  linarith only [hsum]

theorem squad_le_lift {p : Hap → ℝ} (hp : InteriorSimplex p) {w : Fin 5 → ℝ}
    (hw : w ∈ Kquad (theta p)) (x : Cell → ℝ)
    (hx : Wvec (theta p) x = vEpi (theta p) - w) :
    Squad p ≤ ∑ g, cellProb p g * x g ^ 2 := by
  apply le_trans _ (contrast_upper hp _ x hx)
  refine csInf_le ⟨0, ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨z, _, rfl⟩
  exact inv_cost_nonneg hp _

end PhantomEpistasis
