-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Checkerboard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
public import PhantomEpistasis.Defs.Population
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public noncomputable section

namespace PhantomEpistasis
open Finset Matrix

theorem setup_theta_proof (p : Hap → ℝ) (hp : InteriorSimplex p) :
    probEv (tagLaw p) IsCis / probEv (tagLaw p) (fun h h' => geno h h' = (1, 1)) = theta p ∧
      0 < theta p ∧ theta p < 1 ∧
      1 - 2 * theta p = -LD p / (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) := by
  refine ⟨?_, Efficiency.theta_bounds hp⟩
  have ha := hp.1 (0,0)
  have hb := hp.1 (0,1)
  have hc := hp.1 (1,0)
  have hd := hp.1 (1,1)
  simp [tagLaw, probEv, Fintype.sum_prod_type, Fin.sum_univ_two, IsCis, geno, theta]
  field_simp
  ring

theorem thm1_dim_proof (θ : ℝ) : Module.finrank ℝ (Ladd θ) = 4 := by
  have hs : Function.Surjective (Lmap θ) := by
    intro v
    obtain ⟨x,hx⟩ := contrast_onto θ v
    exact ⟨x,(contrast_action θ x).symm.trans hx⟩
  have h := (Lmap θ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi, Module.finrank_pi] at h
  norm_num [Cell] at h
  unfold Ladd
  omega

namespace AdditiveModel
variable {p : Hap → ℝ} {Ω : Type*} [Fintype Ω]

/-- The numerator of an ordered pair's conditional mean factors into two marginals.
Only the genetic part is used here. A residual with zero cell mean leaves the cell means
unchanged, even if it has different means in the two latent phases. -/
theorem pair_moment (hp : InteriorSimplex p) (law : ChromLaw Ω p)
    (m : ℝ) (x : Hap → Ω → ℝ) (a : Hap → ℝ)
    (ha : ∀ h, a h = m/2 + (∑ ω, law.ν h ω * x h ω) / p h) (h k : Hap) :
    ∑ ω, ∑ v, law.ν h ω * law.ν k v * addValue m x h ω k v =
      p h * p k * (a h + a k) := by
  let u := fun i w => m/2 + x i w
  have hu (i : Hap) : ∑ w, law.ν i w * u i w = p i * a i := by
    simp only [u, mul_add, sum_add_distrib, ← sum_mul, law.marg, ha,
      mul_div_cancel₀ _ (hp.1 i).ne']
  have hsplit (ω v : Ω) :
      law.ν h ω * law.ν k v * addValue m x h ω k v =
        (law.ν h ω * u h ω) * law.ν k v + law.ν h ω * (law.ν k v * u k v) := by
    unfold u addValue
    ring
  simp_rw [hsplit, sum_add_distrib, ← mul_sum, law.marg, hu, ← sum_mul, law.marg, hu]
  ring

theorem conditional (hp : InteriorSimplex p) (law : ChromLaw Ω p)
    (m : ℝ) (x : Hap → Ω → ℝ) (a : Hap → ℝ)
    (ha : ∀ h, a h = m/2 + (∑ ω, law.ν h ω * x h ω) / p h)
    (E : Hap → Hap → Prop) [DecidableRel E] :
    condExp law.ν E (addValue m x) =
      (∑ h, ∑ k, if E h k then p h * p k * (a h + a k) else 0) /
        (∑ h, ∑ k, if E h k then p h * p k else 0) := by
  unfold condExp probEv
  congr 1
  · refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    by_cases hh : E h k
    · simp only [hh, ↓reduceIte, pair_moment hp law m x a ha]
    · simp [hh]
  · refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    by_cases hh : E h k <;> simp [hh, ← mul_sum, ← sum_mul, law.marg]

theorem ordered (hp : InteriorSimplex p) (law : ChromLaw Ω p)
    (m : ℝ) (x : Hap → Ω → ℝ) (a : Hap → ℝ)
    (ha : ∀ h, a h = m/2 + (∑ ω, law.ν h ω * x h ω) / p h) (h k : Hap) :
    condExp law.ν (fun i j => i = h ∧ j = k) (addValue m x) = a h + a k := by
  rw [conditional hp law m x a ha]
  simp [ite_and, mul_div_cancel_left₀ _ (mul_pos (hp.1 h) (hp.1 k)).ne']

end AdditiveModel

theorem thm1_cell_means_proof (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω]
    (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (a : Hap → ℝ)
    (ha : ∀ h, a h = μ0 / 2 + (∑ ω, law.ν h ω * x h ω) / p h) (μ : Cell → ℝ)
    (hμ : μ = cellMean law.ν (addValue μ0 x)) :
    μ (0, 0) = 2 * a (0, 0) ∧ μ (0, 1) = a (0, 0) + a (0, 1) ∧ μ (0, 2) = 2 * a (0, 1) ∧
      μ (1, 0) = a (0, 0) + a (1, 0) ∧
      μ (1, 1) = theta p * (a (0, 0) + a (1, 1)) + (1 - theta p) * (a (0, 1) + a (1, 0)) ∧
      μ (1, 2) = a (0, 1) + a (1, 1) ∧ μ (2, 0) = 2 * a (1, 0) ∧
      μ (2, 1) = a (1, 0) + a (1, 1) ∧ μ (2, 2) = 2 * a (1, 1) := by
  have hcell (g : Cell) :
      μ g = (∑ h, ∑ k, if geno h k = g then p h * p k * (a h + a k) else 0) /
        (∑ h, ∑ k, if geno h k = g then p h * p k else 0) := by
    rw [hμ]
    exact AdditiveModel.conditional hp law μ0 x a ha (fun h k => geno h k = g)
  have corner (h : Hap) : p h * p h * (a h + a h) / (p h * p h) = 2 * a h := by
    rw [mul_div_cancel_left₀ _ (mul_pos (hp.1 h) (hp.1 h)).ne', two_mul]
  have edge (h k : Hap) :
      (p h * p k * (a h + a k) + p k * p h * (a k + a h)) / (p h * p k + p k * p h) =
        a h + a k := by
    rw [add_comm (a k), ← add_mul]
    exact mul_div_cancel_left₀ _ (add_pos (mul_pos (hp.1 h) (hp.1 k))
      (mul_pos (hp.1 k) (hp.1 h))).ne'
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [hcell] <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, geno]
  · exact corner _
  · exact edge _ _
  · exact corner _
  · exact edge _ _
  · have h00 := hp.1 (0,0)
    have h01 := hp.1 (0,1)
    have h10 := hp.1 (1,0)
    have h11 := hp.1 (1,1)
    unfold theta
    field_simp
    ring
  · exact edge _ _
  · exact corner _
  · exact edge _ _
  · exact corner _

namespace AdditiveModel

theorem member_corners {p : Hap → ℝ} (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω]
    (law : ChromLaw Ω p) (m : ℝ) (x : Hap → Ω → ℝ) (a : Hap → ℝ)
    (ha : ∀ h, a h = m/2 + (∑ ω, law.ν h ω * x h ω) / p h) :
    let μ := cellMean law.ν (addValue m x)
    μ ∈ Ladd (theta p) ∧ ∀ h, μ (geno h h) = 2*a h := by
  obtain ⟨h00,h01,h02,h10,h11,h12,h20,h21,h22⟩ :=
    thm1_cell_means_proof p hp law m x a ha _ rfl
  constructor
  · change Wvec (theta p) (cellMean law.ν (addValue m x)) = 0
    funext i
    fin_cases i <;> simp [Wvec, W1, W2, W3, W4, W5, h00,h01,h02,h10,h11,h12,h20,h21,h22] <;>
      ring
  · rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h02
    · exact h20
    · exact h22

end AdditiveModel

end PhantomEpistasis
