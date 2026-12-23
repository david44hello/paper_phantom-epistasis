-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

public noncomputable section

namespace PhantomEpistasis
open Finset Matrix

namespace Efficiency

theorem theta_bounds {p : Hap → ℝ} (hp : InteriorSimplex p) :
    0 < theta p ∧ theta p < 1 ∧
      1 - 2 * theta p = -LD p / (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) := by
  have a := mul_pos (hp.1 (0,0)) (hp.1 (1,1))
  have b := mul_pos (hp.1 (0,1)) (hp.1 (1,0))
  refine ⟨div_pos a (add_pos a b), (div_lt_one (add_pos a b)).mpr (lt_add_of_pos_right _ b), ?_⟩
  unfold theta LD
  field_simp
  ring

/-- The two one-coordinate configurations with a single nonzero diagonal. -/
theorem feasible_ray (t s : ℝ) (hs : 0 ≤ s) :
    ![s / 2, s / 2, s / 2, s / 2, s * (1 - t)] ∈ KquadPlus t ∧
    ![s / 2, s / 2, s / 2, s / 2, s * t] ∈ KquadPlus t := by
  constructor
  · refine ⟨1, fun _ => hapVec (1/2) 1 0 (1/2), fun _ => s, ?_, fun _ => hs, ?_⟩
    · rintro _ ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> norm_num [hapVec]
    · funext i
      fin_cases i <;> simp [domW, hapVec] <;> ring
  · refine ⟨1, fun _ => hapVec 1 (1/2) (1/2) 0, fun _ => s, ?_, fun _ => hs, ?_⟩
    · rintro _ ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> norm_num [hapVec]
    · funext i
      fin_cases i <;> simp [domW, hapVec] <;> ring

theorem board_bound {p : Hap → ℝ} (hp : InteriorSimplex p) (s : ℝ)
    (hw : ![s/2, s/2, s/2, s/2, 1 - 2 * theta p] ∈ Kquad (theta p)) :
    Squad p ≤ 1 / 64 * s ^ 2 := by
  let x : Cell → ℝ := fun g => if g.1 = 1 ↔ g.2 = 1 then s/8 else -(s/8)
  have hsq : ∀ g, x g ^ 2 = s ^ 2 / 64 := by
    intro g
    unfold x
    split <;> ring
  apply le_trans (squad_le_lift hp hw x ?_)
  · simp_rw [hsq, ← sum_mul, cell_mass_one hp]
    exact le_of_eq (by ring)
  · funext i
    fin_cases i <;> norm_num [Wvec, W1, W2, W3, W4, W5, x, vEpi] <;> ring

theorem global_at (p : Hap → ℝ) (hp : InteriorSimplex p) (t : ℝ) (ht : theta p = t) :
    Squad p ≤ 1 / 64 * (|1 - 2 * t| / max t (1 - t)) ^ 2 ∧
      1 / 64 * (|1 - 2 * t| / max t (1 - t)) ^ 2 ≤ 1 / 64 := by
  obtain ⟨ht0, ht1, _⟩ := theta_bounds hp
  rw [ht] at ht0 ht1
  have hm : 0 < max t (1 - t) := lt_of_lt_of_le ht0 (le_max_left _ _)
  have h0 := div_nonneg (abs_nonneg (1 - 2*t)) hm.le
  have h1 : |1 - 2 * t| / max t (1 - t) ≤ 1 := by
    rw [div_le_one hm, abs_le]
    constructor <;> linarith [le_max_left t (1 - t), le_max_right t (1 - t)]
  refine ⟨?_, by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]⟩
  rcases le_total t (1 - t) with ht'|ht'
  · rw [max_eq_right ht', abs_of_nonneg (by linarith : 0 ≤ 1 - 2*t)] at h0 ⊢
    apply board_bound hp
    rw [ht, Kquad, Set.mem_union]
    exact Or.inl (by simpa only [div_mul_cancel₀ _ (sub_pos.mpr ht1).ne'] using
      (feasible_ray t _ h0).1)
  · rw [max_eq_left ht', abs_of_nonpos (by linarith : 1 - 2*t ≤ 0)] at h0 ⊢
    rw [← neg_sq (-(1 - 2 * t) / t)]
    apply board_bound hp
    rw [ht]
    right
    change -(![_, _, _, _, _] : Fin 5 → ℝ) ∈ KquadPlus t
    convert (feasible_ray t _ h0).2 using 1
    funext i
    fin_cases i <;> simp [div_mul_cancel₀ _ ht0.ne'] <;> ring

end Efficiency

theorem thm5B_Squad_global_proof (p : Hap → ℝ) (hp : InteriorSimplex p) :
    Squad p ≤ 1 / 64 * (|1 - 2 * theta p| / max (theta p) (1 - theta p)) ^ 2 ∧
      1 / 64 * (|1 - 2 * theta p| / max (theta p) (1 - theta p)) ^ 2 ≤ 1 / 64 := by
  exact Efficiency.global_at p hp _ rfl

end PhantomEpistasis
