-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Phase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

public noncomputable section

namespace PhantomEpistasis
open Finset Matrix

namespace Phase
variable {p : Hap → ℝ} {Ω : Type*} [Fintype Ω]

/-- The two within-chromosome second moments need not be equal.
Their cross term only involves first moments. -/
theorem pair_second (hp : InteriorSimplex p) (law : ChromLaw Ω p)
    (m : ℝ) (x : Hap → Ω → ℝ) (s : ℝ) (a b : Hap → ℝ)
    (ha : ∀ h, a h = m/2 + (∑ ω, law.ν h ω * x h ω) / p h)
    (hb : ∀ h, b h = (∑ ω, law.ν h ω * (m/2 + x h ω)^2) / p h) (h k : Hap) :
    ∑ ω, ∑ v, law.ν h ω * law.ν k v * (addValue m x h ω k v ^ 2 + s) =
      p h * p k * (s + b h + b k + 2*a h*a k) := by
  let u := fun i w => m/2 + x i w
  have hu (i : Hap) : ∑ w, law.ν i w * u i w = p i * a i := by
    simp only [u, mul_add, sum_add_distrib, ← sum_mul, law.marg, ha,
      mul_div_cancel₀ _ (hp.1 i).ne']
  have hv (i : Hap) : ∑ w, law.ν i w * (u i w)^2 = p i * b i := by
    rw [hb, mul_div_cancel₀ _ (hp.1 i).ne']
  have hsplit (ω v : Ω) :
      law.ν h ω * law.ν k v * (addValue m x h ω k v ^ 2 + s) =
        (law.ν h ω * (u h ω)^2) * law.ν k v + law.ν h ω * (law.ν k v * (u k v)^2) +
        2*((law.ν h ω * u h ω)*(law.ν k v * u k v)) + s*(law.ν h ω * law.ν k v) := by
    unfold u addValue
    ring
  simp only [hsplit, sum_add_distrib, ← mul_sum, ← sum_mul, law.marg, hu, hv]
  ring

theorem grid_second (hp : InteriorSimplex p) (law : ChromLaw Ω p)
    (m : ℝ) (x : Hap → Ω → ℝ) (s : ℝ) (a b : Hap → ℝ)
    (ha : ∀ h, a h = m/2 + (∑ ω, law.ν h ω * x h ω) / p h)
    (hb : ∀ h, b h = (∑ ω, law.ν h ω * (m/2 + x h ω)^2) / p h) :
    let f := fun i j => s + b i + b j + 2*a i*a j
    let M := cellMean law.ν (fun h ω k v => addValue m x h ω k v ^ 2 + s)
    M (0,0) = f (0,0) (0,0) ∧ M (0,1) = f (0,0) (0,1) ∧ M (0,2) = f (0,1) (0,1) ∧
    M (1,0) = f (0,0) (1,0) ∧
    M (1,1) = theta p * f (0,0) (1,1) + (1-theta p)*f (0,1) (1,0) ∧
    M (1,2) = f (0,1) (1,1) ∧ M (2,0) = f (1,0) (1,0) ∧
    M (2,1) = f (1,0) (1,1) ∧ M (2,2) = f (1,1) (1,1) := by
  intro f M
  have hc (g : Cell) :
      M g = (∑ h, ∑ k, if geno h k = g then p h * p k * f h k else 0) /
        (∑ h, ∑ k, if geno h k = g then p h * p k else 0) :=
    collapse law _ f (pair_second hp law m x s a b ha hb) (fun h k => geno h k = g)
  have hsym (i j : Hap) : f i j = f j i := by unfold f; ring
  have corner (h : Hap) : p h * p h * f h h / (p h * p h) = f h h :=
    mul_div_cancel_left₀ _ (mul_pos (hp.1 h) (hp.1 h)).ne'
  have edge (h k : Hap) :
      (p h * p k * f h k + p k * p h * f k h) / (p h * p k + p k * p h) = f h k := by
    rw [hsym k h, ← add_mul]
    exact mul_div_cancel_left₀ _ (add_pos (mul_pos (hp.1 h) (hp.1 k))
      (mul_pos (hp.1 k) (hp.1 h))).ne'
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [hc] <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, geno]
  · exact corner _
  · exact edge _ _
  · exact corner _
  · exact edge _ _
  · have h00 := hp.1 (0,0)
    have h01 := hp.1 (0,1)
    have h10 := hp.1 (1,0)
    have h11 := hp.1 (1,1)
    rw [hsym (1,1) (0,0), hsym (1,0) (0,1)]
    unfold theta
    field_simp
    ring
  · exact edge _ _
  · exact corner _
  · exact edge _ _
  · exact corner _

end Phase

theorem thm3_variance_identity_proof (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω]
    (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (σε2 : ℝ) (μ σ2 : Cell → ℝ)
    (hμ : μ = cellMean law.ν (addValue μ0 x)) (hσ : σ2 = cellVar law.ν (addValue μ0 x) σε2) :
    dVar (theta p) σ2 = theta p * (1 - theta p) * IAA μ ^ 2 / 4 ∧ 0 ≤ dVar (theta p) σ2 ∧
      σ2 (0, 1) = (σ2 (0, 0) + σ2 (0, 2)) / 2 ∧ σ2 (1, 0) = (σ2 (0, 0) + σ2 (2, 0)) / 2 ∧
      σ2 (1, 2) = (σ2 (0, 2) + σ2 (2, 2)) / 2 ∧ σ2 (2, 1) = (σ2 (2, 0) + σ2 (2, 2)) / 2 := by
  let a := fun h => μ0/2 + (∑ ω, law.ν h ω * x h ω) / p h
  let b := fun h => (∑ ω, law.ν h ω * (μ0/2 + x h ω)^2) / p h
  let M := cellMean law.ν (fun h ω k v => addValue μ0 x h ω k v ^ 2 + σε2)
  have hv (g : Cell) : σ2 g = M g - μ g ^ 2 := by rw [hσ, hμ]; rfl
  obtain ⟨h00,h01,h02,h10,h11,h12,h20,h21,h22⟩ :=
    thm1_cell_means_proof p hp law μ0 x a (fun _ => rfl) μ hμ
  have hs := Phase.grid_second hp law μ0 x σε2 a b (fun _ => rfl) (fun _ => rfl)
  change M (0,0) = _ ∧ M (0,1) = _ ∧ M (0,2) = _ ∧ M (1,0) = _ ∧ M (1,1) = _ ∧
    M (1,2) = _ ∧ M (2,0) = _ ∧ M (2,1) = _ ∧ M (2,2) = _ at hs
  obtain ⟨s00,s01,s02,s10,s11,s12,s20,s21,s22⟩ := hs
  have hmain : dVar (theta p) σ2 = theta p * (1 - theta p) * IAA μ ^ 2 / 4 := by
    simp only [dVar, IAA, hv, s00,s02,s11,s20,s22, h00,h02,h11,h20,h22]
    ring
  refine ⟨hmain, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ht,ht',_⟩ := Efficiency.theta_bounds hp
    rw [hmain]
    exact div_nonneg (mul_nonneg (mul_nonneg ht.le (sub_pos.mpr ht').le) (sq_nonneg _))
      (by norm_num)
  all_goals
    simp only [hv, s00,s01,s02,s10,s12,s20,s21,s22, h00,h01,h02,h10,h12,h20,h21,h22]
    ring

end PhantomEpistasis
