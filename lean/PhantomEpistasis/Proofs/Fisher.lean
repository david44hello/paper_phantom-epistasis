-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Likelihood
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The influence of the cell frequencies on the estimate, and the Fisher information

The fixed-point equations of the EM step are linear in the haplotype frequencies once the phase probability is given. So the estimate of `θ` solves one
scalar equation, and its first-order change is an explicit combination of the changes of the nine cell frequencies. The variance of this combination is the
Fisher expression `∇θᵀ I⁻¹ ∇θ`. -/

public noncomputable section

namespace PhantomEpistasis

open Finset Matrix

namespace Likelihood

/-! ## The first-order change of the estimate -/

/-- The factor `κ = (1 - u)(1 - θ) + uθ` with `u = p₀₀ + p₁₁`. -/
@[expose] def kappa (p : Hap → ℝ) : ℝ := (1 - (p (0, 0) + p (1, 1))) * (1 - theta p) + (p (0, 0) + p (1, 1)) * theta p

/-- The haplotype score `±θ(1 - θ)/(κ p_h)`, with sign `+` for the haplotypes `00` and `11`. -/
@[expose] def hapScore (p : Hap → ℝ) : Hap → ℝ :=
  hapVec (theta p * (1 - theta p) / (kappa p * p (0, 0))) (-(theta p * (1 - theta p) / (kappa p * p (0, 1)))) (-(theta p * (1 - theta p) / (kappa p * p (1, 0))))
    (theta p * (1 - theta p) / (kappa p * p (1, 1)))

/-- The first-order weight of the frequency of each genotype cell in the estimate of `θ`. -/
@[expose] def influence (p : Hap → ℝ) (g : Cell) : ℝ :=
  !![hapScore p (0, 0), (hapScore p (0, 0) + hapScore p (0, 1)) / 2, hapScore p (0, 1);
     (hapScore p (0, 0) + hapScore p (1, 0)) / 2,
       theta p * (1 - theta p) * (2 * (p (0, 0) + p (1, 1)) - 1) / (2 * (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) * kappa p),
       (hapScore p (0, 1) + hapScore p (1, 1)) / 2;
     hapScore p (1, 0), (hapScore p (1, 0) + hapScore p (1, 1)) / 2, hapScore p (1, 1)] g.1 g.2

theorem four_pos {p : Hap → ℝ} (hp : InteriorSimplex p) : 0 < p (0, 0) ∧ 0 < p (0, 1) ∧ 0 < p (1, 0) ∧ 0 < p (1, 1) ∧ p (0, 0) + p (0, 1) + (p (1, 0) + p (1, 1)) = 1 :=
  ⟨hp.1 _, hp.1 _, hp.1 _, hp.1 _, by rw [← sum_haps]; exact hp.2⟩

theorem kappa_pos {p : Hap → ℝ} (hp : InteriorSimplex p) : 0 < kappa p := by
  obtain ⟨a0, a1, a2, a3, hs⟩ := four_pos hp
  obtain ⟨t0, t1⟩ := theta_mem hp
  have h1 : 0 < 1 - (p (0, 0) + p (1, 1)) := by linarith
  have h2 : 0 < 1 - theta p := by linarith
  unfold kappa
  positivity

/-- The two products of haplotype frequencies in terms of `θ`. -/
theorem products {p : Hap → ℝ} (hp : InteriorSimplex p) :
    p (0, 0) * p (1, 1) = theta p * (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) ∧ p (0, 1) * p (1, 0) = (1 - theta p) * (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) := by
  obtain ⟨a0, a1, a2, a3, _⟩ := four_pos hp
  have hZ : p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0) ≠ 0 := by positivity
  constructor <;> unfold theta <;> field_simp
  ring

/-! The algebra of the scalar equation, in real variables: `a, b, c, e` are the four haplotype frequencies, `t` is `θ`, `s` the estimate, `x` the change of a cell
frequency and `r` a fitted frequency. -/

section Algebra

variable {a b c e t s Z x00 x01 x02 x10 x11 x12 x20 x21 x22 r00 r01 r10 r11 : ℝ}

theorem change_same (hs : a + b + (c + e) = 1) (hA : a * e = t * Z) (hB : b * c = (1 - t) * Z)
    (h : r00 = (2 * (a ^ 2 + x00) + (2 * a * b + x01) + (2 * a * c + x10) + (2 * (a * e + b * c) + x11) * s) / 2) :
    r00 - a = x00 + x01 / 2 + x10 / 2 + x11 * t / 2 + Z * (s - t) + x11 * (s - t) / 2 := by
  linear_combination h + a * hs + (s - 1) * hA + s * hB

theorem change_other (hs : a + b + (c + e) = 1) (hA : a * e = t * Z) (hB : b * c = (1 - t) * Z)
    (h : r01 = (2 * (b ^ 2 + x02) + (2 * a * b + x01) + (2 * b * e + x12) + (2 * (a * e + b * c) + x11) * (1 - s)) / 2) :
    r01 - b = x02 + x01 / 2 + x12 / 2 + x11 * (1 - t) / 2 - Z * (s - t) - x11 * (s - t) / 2 := by
  linear_combination h + b * hs + (1 - s) * hA - s * hB

/-- The quadratic part of the scalar equation. -/
@[expose] def quadratic (a b c e t d x y00 y01 y10 y11 : ℝ) : ℝ :=
  (1 - t) * (y00 * y11) + -t * (y01 * y10) + -a * (d * y11) + -e * (d * y00) + -d * (y00 * y11) + -b * (d * y10) + -c * (d * y01) + -d * (y01 * y10) +
    ((1 - t) * (a + e) + t * (b + c)) / 2 * (x * d)

theorem scalar_equation {k l00 l01 l10 l11 : ℝ} (hs : a + b + (c + e) = 1) (hA : a * e = t * Z) (hB : b * c = (1 - t) * Z)
    (hk : k = (1 - (a + e)) * (1 - t) + (a + e) * t) (h : (1 - s) * (r00 * r11) - s * (r01 * r10) = 0) (g00 : r00 - a = l00 + Z * (s - t) + x11 * (s - t) / 2)
    (g01 : r01 - b = l01 - Z * (s - t) - x11 * (s - t) / 2) (g10 : r10 - c = l10 - Z * (s - t) - x11 * (s - t) / 2)
    (g11 : r11 - e = l11 + Z * (s - t) + x11 * (s - t) / 2) :
    Z * k * (s - t) = (1 - t) * (a * l11 + e * l00) - t * (b * l10 + c * l01) + quadratic a b c e t (s - t) x11 (r00 - a) (r01 - b) (r10 - c) (r11 - e) := by
  unfold quadratic
  rw [hk]
  linear_combination (-1) * h + (1 - t) * a * g11 + (1 - t) * e * g00 - t * b * g10 - t * c * g01 + (1 - s) * hA - s * hB + Z * (s - t) * t * hs

theorem product_bound {w x y : ℝ} (h : |w| ≤ 1) : |w * (x * y)| ≤ (x ^ 2 + y ^ 2) / 2 := by
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) h).trans ?_
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

theorem quadratic_bound {d x y00 y01 y10 y11 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hs : a + b + (c + e) = 1) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hd : |d| ≤ 1) : |quadratic a b c e t d x y00 y01 y10 y11| ≤ 2 * (y00 ^ 2 + y01 ^ 2 + (y10 ^ 2 + y11 ^ 2)) + 3 * d ^ 2 + x ^ 2 := by
  have unit {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : |w| ≤ 1 := by rwa [abs_of_nonneg h0]
  have unit' {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : |-w| ≤ 1 := by rw [abs_neg]; exact unit h0 h1
  have b1 := abs_le.mp (product_bound (x := y00) (y := y11) (unit (show 0 ≤ 1 - t by linarith) (by linarith)))
  have b2 := abs_le.mp (product_bound (x := y01) (y := y10) (unit' h0 h1))
  have b3 := abs_le.mp (product_bound (x := d) (y := y11) (unit' ha (by linarith)))
  have b4 := abs_le.mp (product_bound (x := d) (y := y00) (unit' he (by linarith)))
  have b5 := abs_le.mp (product_bound (x := y00) (y := y11) (show |-d| ≤ 1 by rwa [abs_neg]))
  have b6 := abs_le.mp (product_bound (x := d) (y := y10) (unit' hb (by linarith)))
  have b7 := abs_le.mp (product_bound (x := d) (y := y01) (unit' hc (by linarith)))
  have b8 := abs_le.mp (product_bound (x := y01) (y := y10) (show |-d| ≤ 1 by rwa [abs_neg]))
  have hw0 : 0 ≤ ((1 - t) * (a + e) + t * (b + c)) / 2 := by
    have : 0 ≤ 1 - t := by linarith
    positivity
  have hw1 : ((1 - t) * (a + e) + t * (b + c)) / 2 ≤ 1 := by nlinarith
  have b9 := abs_le.mp (product_bound (x := x) (y := d) (unit hw0 hw1))
  have s1 := sq_nonneg y00
  have s2 := sq_nonneg y01
  have s3 := sq_nonneg y10
  have s4 := sq_nonneg y11
  have s5 := sq_nonneg d
  have s6 := sq_nonneg x
  unfold quadratic
  rw [abs_le]
  constructor <;> linarith

theorem weight_sum {k : ℝ} (hs : a + b + (c + e) = 1) (hZ : Z ≠ 0) (hk : k ≠ 0) :
    (1 - t) * e / (Z * k) * x00 + ((1 - t) * e / (Z * k) + -(t * c / (Z * k))) / 2 * x01 + -(t * c / (Z * k)) * x02 +
        (((1 - t) * e / (Z * k) + -(t * b / (Z * k))) / 2 * x10 + t * (1 - t) * (2 * (a + e) - 1) / (2 * Z * k) * x11 +
          (-(t * c / (Z * k)) + (1 - t) * a / (Z * k)) / 2 * x12) +
        (-(t * b / (Z * k)) * x20 + (-(t * b / (Z * k)) + (1 - t) * a / (Z * k)) / 2 * x21 + (1 - t) * a / (Z * k) * x22) =
      ((1 - t) * (a * (x22 + x12 / 2 + x21 / 2 + x11 * t / 2) + e * (x00 + x01 / 2 + x10 / 2 + x11 * t / 2)) -
        t * (b * (x20 + x10 / 2 + x21 / 2 + x11 * (1 - t) / 2) + c * (x02 + x01 / 2 + x12 / 2 + x11 * (1 - t) / 2))) / (Z * k) := by
  field_simp
  linear_combination (t * (1 - t) * x11) * hs

end Algebra

/-- The haplotype scores in terms of the products of frequencies. -/
theorem hapScore_eq {p : Hap → ℝ} (hp : InteriorSimplex p) :
    hapScore p (0, 0) = (1 - theta p) * p (1, 1) / ((p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) * kappa p) ∧
      hapScore p (0, 1) = -(theta p * p (1, 0) / ((p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) * kappa p)) ∧
      hapScore p (1, 0) = -(theta p * p (0, 1) / ((p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) * kappa p)) ∧
      hapScore p (1, 1) = (1 - theta p) * p (0, 0) / ((p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) * kappa p) := by
  obtain ⟨a0, a1, a2, a3, _⟩ := four_pos hp
  obtain ⟨hA, hB⟩ := products hp
  have hκ := kappa_pos hp
  have hZ : 0 < p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0) := by positivity
  generalize p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0) = Z at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hapScore, hapVec] <;> rw [div_eq_div_iff (by positivity) (by positivity)]
  · linear_combination (-(1 - theta p) * kappa p) * hA
  · linear_combination (-(theta p) * kappa p) * hB
  · linear_combination (-(theta p) * kappa p) * hB
  · linear_combination (-(1 - theta p) * kappa p) * hA

/-- The estimate differs from `θ` by the influence-weighted changes of the cell frequencies, up to a quadratic term. -/
theorem first_order (p : Hap → ℝ) (hp : InteriorSimplex p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Cell → ℕ) (r : Hap → ℝ) (M : ℝ), (∀ g, 1 ≤ n g) → IsMaxLikelihood n r →
    ∑ g, (n g : ℝ) = M → |theta r - theta p - ∑ g, influence p g * (n g / M - cellProb p g)| ≤ C * chiSq p fun g => n g / M := by
  obtain ⟨a0, a1, a2, a3, hs⟩ := four_pos hp
  obtain ⟨t0, t1⟩ := theta_mem hp
  obtain ⟨hA, hB⟩ := products hp
  obtain ⟨q00, q01, q10, q11⟩ := hapScore_eq hp
  have hκ := kappa_pos hp
  have hκdef : kappa p = (1 - (p (0, 0) + p (1, 1))) * (1 - theta p) + (p (0, 0) + p (1, 1)) * theta p := rfl
  have hZ : 0 < p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0) := by positivity
  have hcenter : influence p (1, 1) = theta p * (1 - theta p) * (2 * (p (0, 0) + p (1, 1)) - 1) / (2 * (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) * kappa p) := rfl
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0) := ⟨_, rfl⟩
  rw [← hZdef] at hA hB q00 q01 q10 q11 hZ hcenter
  refine ⟨(9 + 48 / Z ^ 2) / (Z * kappa p), by positivity, fun n r M hn h hsum => ?_⟩
  have hM : 0 < M := by
    rw [← hsum]
    exact sum_pos (fun g _ => by exact_mod_cast hn g) univ_nonempty
  have hr := max_interior h hn
  obtain ⟨s0, s1⟩ := theta_mem hr
  obtain ⟨hA', hB'⟩ := products hr
  have fix := max_fixed h hn
  rw [hsum] at fix
  obtain ⟨φ, hφdef⟩ : ∃ φ : Cell → ℝ, ∀ g, φ g = n g / M - cellProb p g := ⟨_, fun _ => rfl⟩
  have hφ (g : Cell) : (n g : ℝ) / M = cellProb p g + φ g := by rw [hφdef]; ring
  have f00 : r (0, 0) = (2 * (n (0, 0) / M) + n (0, 1) / M + n (1, 0) / M + n (1, 1) / M * theta r) / 2 := by
    conv_lhs => rw [← fix]
    simp [emStep]
  have f01 : r (0, 1) = (2 * (n (0, 2) / M) + n (0, 1) / M + n (1, 2) / M + n (1, 1) / M * (1 - theta r)) / 2 := by
    conv_lhs => rw [← fix]
    simp [emStep]
  have f10 : r (1, 0) = (2 * (n (2, 0) / M) + n (1, 0) / M + n (2, 1) / M + n (1, 1) / M * (1 - theta r)) / 2 := by
    conv_lhs => rw [← fix]
    simp [emStep]
  have f11 : r (1, 1) = (2 * (n (2, 2) / M) + n (1, 2) / M + n (2, 1) / M + n (1, 1) / M * theta r) / 2 := by
    conv_lhs => rw [← fix]
    simp [emStep]
  rw [hφ, hφ, hφ, hφ, prob_00, prob_01, prob_10, prob_11] at f00
  rw [hφ, hφ, hφ, hφ, prob_02, prob_01, prob_12, prob_11] at f01
  rw [hφ, hφ, hφ, hφ, prob_20, prob_10, prob_21, prob_11] at f10
  rw [hφ, hφ, hφ, hφ, prob_22, prob_12, prob_21, prob_11] at f11
  have g00 := change_same hs hA hB f00
  have g01 := change_other hs hA hB f01
  have g10 : r (1, 0) - p (1, 0) = φ (2, 0) + φ (1, 0) / 2 + φ (2, 1) / 2 + φ (1, 1) * (1 - theta p) / 2 - Z * (theta r - theta p) - φ (1, 1) * (theta r - theta p) / 2 := by
    linear_combination f10 + p (1, 0) * hs + (1 - theta r) * hA - theta r * hB
  have g11 : r (1, 1) - p (1, 1) = φ (2, 2) + φ (1, 2) / 2 + φ (2, 1) / 2 + φ (1, 1) * theta p / 2 + Z * (theta r - theta p) + φ (1, 1) * (theta r - theta p) / 2 := by
    linear_combination f11 + p (1, 1) * hs + (theta r - 1) * hA + theta r * hB
  have scalar : (1 - theta r) * (r (0, 0) * r (1, 1)) - theta r * (r (0, 1) * r (1, 0)) = 0 := by linear_combination (1 - theta r) * hA' - theta r * hB'
  have lin := scalar_equation hs hA hB hκdef scalar g00 g01 g10 g11
  have hd1 : |theta r - theta p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hq := quadratic_bound (x := φ (1, 1)) (y00 := r (0, 0) - p (0, 0)) (y01 := r (0, 1) - p (0, 1)) (y10 := r (1, 0) - p (1, 0)) (y11 := r (1, 1) - p (1, 1))
    a0.le a1.le a2.le a3.le hs t0.le t1.le hd1
  generalize quadratic (p (0, 0)) (p (0, 1)) (p (1, 0)) (p (1, 1)) (theta p) (theta r - theta p) (φ (1, 1)) (r (0, 0) - p (0, 0)) (r (0, 1) - p (0, 1))
    (r (1, 0) - p (1, 0)) (r (1, 1) - p (1, 1)) = W at lin hq
  have weights := weight_sum (x00 := φ (0, 0)) (x01 := φ (0, 1)) (x02 := φ (0, 2)) (x10 := φ (1, 0)) (x11 := φ (1, 1)) (x12 := φ (1, 2)) (x20 := φ (2, 0))
    (x21 := φ (2, 1)) (x22 := φ (2, 2)) (t := theta p) hs hZ.ne' hκ.ne'
  have hsum9 : ∑ g, influence p g * (n g / M - cellProb p g) = hapScore p (0, 0) * φ (0, 0) + (hapScore p (0, 0) + hapScore p (0, 1)) / 2 * φ (0, 1) + hapScore p (0, 1) * φ (0, 2) +
      ((hapScore p (0, 0) + hapScore p (1, 0)) / 2 * φ (1, 0) + influence p (1, 1) * φ (1, 1) + (hapScore p (0, 1) + hapScore p (1, 1)) / 2 * φ (1, 2)) +
      (hapScore p (1, 0) * φ (2, 0) + (hapScore p (1, 0) + hapScore p (1, 1)) / 2 * φ (2, 1) + hapScore p (1, 1) * φ (2, 2)) := by
    simp_rw [← hφdef]
    rw [sum_cells]
    rfl
  rw [hsum9, hcenter, q00, q01, q10, q11, weights]
  have hZk : 0 < Z * kappa p := mul_pos hZ hκ
  have hd : theta r - theta p = (Z * kappa p * (theta r - theta p)) / (Z * kappa p) := by rw [mul_div_cancel_left₀ _ hZk.ne']
  rw [hd, ← sub_div, lin, add_sub_cancel_left, abs_div, abs_of_pos hZk, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (hq.trans ?_) hZk.le
  have dist := max_distance h hp hM hsum
  have lip := theta_lipschitz h.1 hp
  rw [← hZdef] at lip
  have hd2 : (theta r - theta p) ^ 2 ≤ 16 / Z ^ 2 * chiSq p fun g => (n g : ℝ) / M := by
    refine lip.trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  have hφ2 : φ (1, 1) ^ 2 ≤ chiSq p fun g => (n g : ℝ) / M := by
    have h1 : φ (1, 1) ^ 2 / cellProb p (1, 1) ≤ chiSq p fun g => (n g : ℝ) / M := by
      rw [hφdef]
      exact single_le_sum (f := fun g => ((n g : ℝ) / M - cellProb p g) ^ 2 / cellProb p g) (fun g _ => div_nonneg (sq_nonneg _) (cell_mass_pos hp g).le)
        (mem_univ ((1, 1) : Cell))
    have hP := cell_mass_pos hp (1, 1)
    have hP1 : cellProb p (1, 1) ≤ 1 := by
      rw [← cell_mass_one hp]
      exact single_le_sum (f := fun g => cellProb p g) (fun g _ => (cell_mass_pos hp g).le) (mem_univ ((1, 1) : Cell))
    refine le_trans ?_ h1
    rw [le_div_iff₀ hP]
    exact mul_le_of_le_one_right (sq_nonneg _) hP1
  rw [sum_haps] at dist
  have e : (9 + 48 / Z ^ 2) * (chiSq p fun g => (n g : ℝ) / M) = 2 * (4 * chiSq p fun g => (n g : ℝ) / M) + 3 * (16 / Z ^ 2 * chiSq p fun g => (n g : ℝ) / M) +
      chiSq p fun g => (n g : ℝ) / M := by ring
  rw [e]
  linarith

end Likelihood

end PhantomEpistasis
