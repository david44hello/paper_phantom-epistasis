-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Checkerboard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

public noncomputable section

namespace PhantomEpistasis
open Finset Matrix

namespace Efficiency

/-- Linear functional combining the upper and lower pairs of edges with the fifth contrast. -/
@[expose] def dual (a b : ℝ) : Fin 5 → ℝ := ![-a, -a, -b, -b, 1]

/-- An inequality for one coordinate extends to all nonnegative weighted sums. -/
@[expose] def Supports (t a b : ℝ) : Prop :=
  ∀ x y z v : ℝ, t * (x-v)^2 + (1-t) * (y-z)^2 ≤
    2*a*((x-y)^2 + (x-z)^2) + 2*b*((y-v)^2 + (z-v)^2)

theorem supports_euler (t m : ℝ) (ht : t ≤ m) (ht' : 1-t ≤ m) :
    Supports t (m/2) (m/2) := by
  intro x y z v
  have hm : 0 ≤ m := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (x-v)),
    mul_le_mul_of_nonneg_right ht' (sq_nonneg (y-z)),
    mul_nonneg hm (sq_nonneg (x+v-y-z))]

theorem dual_formula (a b : ℝ) (w : Fin 5 → ℝ) :
    dual a b ⬝ᵥ w = w 4 - a * (w 0 + w 1) - b * (w 2 + w 3) := by
  simp [dual, dotProduct, Fin.sum_univ_succ]
  ring

theorem dual_sign {t a b : ℝ} (h : Supports t a b) {w : Fin 5 → ℝ} (hw : w ∈ KquadPlus t) :
    dual a b ⬝ᵥ w ≤ 0 := by
  obtain ⟨K,q,d,_,hd,rfl⟩ := hw
  rw [dual_formula, sub_nonpos, sub_le_iff_le_add]
  simp only [domW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  have hk := mul_le_mul_of_nonneg_left (h (q k (0,0)) (q k (0,1)) (q k (1,0))
    (q k (1,1))) (hd k)
  linarith only [hk]

theorem last_sign {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {w : Fin 5 → ℝ} (hw : w ∈ KquadPlus t) :
    0 ≤ dual 0 0 ⬝ᵥ w := by
  obtain ⟨K,q,d,_,hd,rfl⟩ := hw
  rw [dual_formula]
  simp [domW]
  apply sum_nonneg
  intro k _
  exact mul_nonneg (hd k) (add_nonneg (mul_nonneg ht (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg _)))

@[expose] def variance (p : Hap → ℝ) (a b : ℝ) : ℝ :=
  dual a b ⬝ᵥ (SigmaW p *ᵥ dual a b)

theorem variance_pos {p : Hap → ℝ} (hp : InteriorSimplex p) (a b : ℝ) :
    0 < variance p a b := by
  have hn : dual a b ≠ 0 := fun h => by simpa [dual] using congrFun h 4
  simpa [variance] using (sigma_positive hp).dotProduct_mulVec_pos hn

theorem lower_one {p : Hap → ℝ} (hp : InteriorSimplex p) (w : Fin 5 → ℝ) (a b : ℝ)
    (h : (1 - 2 * theta p) * (dual a b ⬝ᵥ w) ≤ 0) :
    (1 - 2 * theta p)^2 / variance p a b ≤
      (vEpi (theta p) - w) ⬝ᵥ ((SigmaW p)⁻¹ *ᵥ (vEpi (theta p) - w)) := by
  rw [div_le_iff₀ (variance_pos hp a b), mul_comm _ (variance p a b)]
  apply le_trans _ (contrast_lower hp _ (dual a b))
  have hv : dual a b ⬝ᵥ vEpi (theta p) = 1 - 2 * theta p := by rw [dual_formula]; simp [vEpi]
  rw [dotProduct_sub, hv]
  nlinarith only [h, sq_nonneg (dual a b ⬝ᵥ w)]

theorem cone_inhabited (t : ℝ) : (0 : Fin 5 → ℝ) ∈ Kquad t := by
  left
  refine ⟨0, 0, 0, fun k => Fin.elim0 k, fun k => Fin.elim0 k, ?_⟩
  funext i
  fin_cases i <;> simp [domW]

/-- Each sign of the cone lies in a half-space. At least one of the two dual contrasts
separates the target from each feasible point, regardless of the sign of the target. -/
theorem dual_bound {p : Hap → ℝ} (hp : InteriorSimplex p)
    {a b : ℝ} (hs : Supports (theta p) a b) :
    min ((1 - 2 * theta p)^2 / variance p a b)
      ((1 - 2 * theta p)^2 / variance p 0 0) ≤ Squad p := by
  refine le_csInf ⟨_, 0, cone_inhabited _, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨ht0, ht1, _⟩ := theta_bounds hp
  have ha := lower_one hp w a b
  have hb := lower_one hp w 0 0
  rcases hw with hw|hw
  · have ha' := dual_sign hs hw
    have hb' := last_sign ht0.le ht1.le hw
    rcases le_total 0 (1 - 2 * theta p) with hu|hu
    · exact min_le_of_left_le (ha (mul_nonpos_of_nonneg_of_nonpos hu ha'))
    · exact min_le_of_right_le (hb (mul_nonpos_of_nonpos_of_nonneg hu hb'))
  · have ha' := dual_sign hs hw
    have hb' := last_sign ht0.le ht1.le hw
    rw [dotProduct_neg, neg_nonpos] at ha'
    rw [dotProduct_neg, neg_nonneg] at hb'
    rcases le_total 0 (1 - 2 * theta p) with hu|hu
    · exact min_le_of_right_le (hb (mul_nonpos_of_nonneg_of_nonpos hu hb'))
    · exact min_le_of_left_le (ha (mul_nonpos_of_nonpos_of_nonneg hu ha'))

theorem squad_nonneg {p : Hap → ℝ} (hp : InteriorSimplex p) : 0 ≤ Squad p := by
  refine le_csInf ⟨_, 0, cone_inhabited _, rfl⟩ ?_
  rintro _ ⟨w, _, rfl⟩
  exact inv_cost_nonneg hp _

theorem phase_ne_zero {p : Hap → ℝ} (hp : InteriorSimplex p) (hd : LD p ≠ 0) :
    1 - 2 * theta p ≠ 0 := by
  rw [(theta_bounds hp).2.2]
  exact div_ne_zero (neg_ne_zero.mpr hd) (add_pos (mul_pos (hp.1 _) (hp.1 _))
    (mul_pos (hp.1 _) (hp.1 _))).ne'

theorem squad_pos {p : Hap → ℝ} (hp : InteriorSimplex p) (hd : LD p ≠ 0) :
    0 < Squad p := by
  obtain ⟨h0, h1, _⟩ := theta_bounds hp
  have sqpos := sq_pos_of_ne_zero (phase_ne_zero hp hd)
  exact lt_of_lt_of_le (lt_min (div_pos sqpos (variance_pos hp _ _))
    (div_pos sqpos (variance_pos hp _ _)))
    (dual_bound hp (supports_euler (theta p) 1 h1.le (by linarith)))

end Efficiency

theorem thm6_Squad_pos_proof {A : Type*} [Fintype A] (ps : A → Hap → ℝ)
    (hps : ∀ a, InteriorSimplex (ps a)) (w : A → ℝ) (hw : ∀ a, 0 < w a) :
    (∀ a, 0 ≤ Squad (ps a)) ∧ (∀ a, LD (ps a) ≠ 0 → 0 < Squad (ps a)) ∧
      ((∃ a, LD (ps a) ≠ 0) → 0 < ∑ a, w a * Squad (ps a)) := by
  refine ⟨fun a => Efficiency.squad_nonneg (hps a), fun a => Efficiency.squad_pos (hps a), ?_⟩
  rintro ⟨a, ha⟩
  exact sum_pos' (fun i _ => mul_nonneg (hw i).le (Efficiency.squad_nonneg (hps i)))
    ⟨a, mem_univ _, mul_pos (hw a) (Efficiency.squad_pos (hps a) ha)⟩

end PhantomEpistasis
