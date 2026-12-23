-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Fisher
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The Fisher information matrix of the unphased genotype

The partial derivatives are computed along the three coordinate directions. The influence weights are the combination of the scores with the coefficients
`c = (ε, -ε, -ε)`, `ε = θ(1 - θ)/(2κ)`. So `I c = ∇θ`, and `∇θᵀ I⁻¹ ∇θ = ∇θ · c` is the variance of the influence of one individual. -/

public noncomputable section

namespace PhantomEpistasis

open Finset Matrix

namespace Likelihood

/-- The direction of the coordinate `a` in the space of haplotype frequencies: the last frequency changes by the opposite amount. -/
@[expose] def direction (a : Fin 3) : Hap → ℝ := hapVec ((![1, 0, 0] : Fin 3 → ℝ) a) ((![0, 1, 0] : Fin 3 → ℝ) a) ((![0, 0, 1] : Fin 3 → ℝ) a) (-1)

/-- The change of the probability of cell `g` when the haplotype frequencies change by `δ`. -/
@[expose] def slope (p δ : Hap → ℝ) (g : Cell) : ℝ := ∑ h, ∑ h', if geno h h' = g then δ h * p h' + p h * δ h' else 0

theorem slope_cells (p δ : Hap → ℝ) :
    slope p δ (0, 0) = 2 * p (0, 0) * δ (0, 0) ∧ slope p δ (0, 1) = 2 * (δ (0, 0) * p (0, 1) + p (0, 0) * δ (0, 1)) ∧ slope p δ (0, 2) = 2 * p (0, 1) * δ (0, 1) ∧
      slope p δ (1, 0) = 2 * (δ (0, 0) * p (1, 0) + p (0, 0) * δ (1, 0)) ∧
      slope p δ (1, 1) = 2 * (δ (0, 0) * p (1, 1) + p (0, 0) * δ (1, 1) + δ (0, 1) * p (1, 0) + p (0, 1) * δ (1, 0)) ∧
      slope p δ (1, 2) = 2 * (δ (0, 1) * p (1, 1) + p (0, 1) * δ (1, 1)) ∧ slope p δ (2, 0) = 2 * p (1, 0) * δ (1, 0) ∧
      slope p δ (2, 1) = 2 * (δ (1, 0) * p (1, 1) + p (1, 0) * δ (1, 1)) ∧ slope p δ (2, 2) = 2 * p (1, 1) * δ (1, 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [slope, geno, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

/-- Moving one coordinate moves the frequencies along its direction. -/
theorem fromCoords_line {p : Hap → ℝ} (hp : InteriorSimplex p) (a : Fin 3) (x : ℝ) :
    fromCoords (Function.update (coords p) a x) = fun h => p h + (x - coords p a) * direction a h := by
  obtain ⟨_, _, _, _, hs⟩ := four_pos hp
  funext h
  obtain ⟨i, j⟩ := h
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [fromCoords, coords, direction, hapVec, Function.update] <;> linarith

theorem cellProb_line (p δ : Hap → ℝ) (y : ℝ) (g : Cell) : cellProb (fun h => p h + y * δ h) g = cellProb p g + y * slope p δ g + y ^ 2 * cellProb δ g := by
  unfold cellProb slope
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem line_deriv (f : ℝ → ℝ) (x0 : ℝ) {f' : ℝ} (h : HasDerivAt f f' 0) : HasDerivAt (fun x => f (x - x0)) f' x0 := by
  have h2 : HasDerivAt f f' (x0 - x0) := by rwa [sub_self]
  exact h2.comp_sub_const x0 x0

theorem gradient_log {p : Hap → ℝ} (hp : InteriorSimplex p) (g : Cell) (a : Fin 3) :
    gradient (fun r => Real.log (cellProb r g)) p a = slope p (direction a) g / cellProb p g := by
  unfold gradient
  simp_rw [fromCoords_line hp a]
  refine (line_deriv (fun y => Real.log (cellProb (fun h => p h + y * direction a h) g)) (coords p a) ?_).deriv
  simp_rw [cellProb_line]
  have h1 : HasDerivAt (fun y : ℝ => cellProb p g + y * slope p (direction a) g + y ^ 2 * cellProb (direction a) g) (slope p (direction a) g) 0 := by
    have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const (slope p (direction a) g)).const_add (cellProb p g)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (cellProb (direction a) g))
    convert h2 using 1
    · funext y
      simp
    · simp
  have h3 := h1.log (by simpa using (cell_mass_pos hp g).ne')
  simpa using h3

/-- The change of `θ` when the haplotype frequencies change by `δ`. -/
@[expose] def thetaSlope (p δ : Hap → ℝ) : ℝ :=
  ((1 - theta p) * (δ (0, 0) * p (1, 1) + p (0, 0) * δ (1, 1)) - theta p * (δ (0, 1) * p (1, 0) + p (0, 1) * δ (1, 0))) /
    (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0))

theorem gradient_theta {p : Hap → ℝ} (hp : InteriorSimplex p) (a : Fin 3) : gradient theta p a = thetaSlope p (direction a) := by
  obtain ⟨a0, a1, a2, a3, _⟩ := four_pos hp
  have hZ : p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0) ≠ 0 := by positivity
  unfold gradient
  simp_rw [fromCoords_line hp a]
  refine (line_deriv (fun y => theta fun h => p h + y * direction a h) (coords p a) ?_).deriv
  have lin (h : Hap) : HasDerivAt (fun y : ℝ => p h + y * direction a h) (direction a h) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (direction a h)).const_add (p h)
  have hA := (lin (0, 0)).mul (lin (1, 1))
  have hB := (lin (0, 1)).mul (lin (1, 0))
  have h := hA.div (hA.add hB) (by simpa using hZ)
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, zero_mul, add_zero]
  unfold thetaSlope theta
  field_simp
  ring

/-- The coefficients of the scores in the influence weights. -/
@[expose] def scoreCoef (p : Hap → ℝ) : Fin 3 → ℝ :=
  ![theta p * (1 - theta p) / (2 * kappa p), -(theta p * (1 - theta p) / (2 * kappa p)), -(theta p * (1 - theta p) / (2 * kappa p))]

/-- The same coefficients as a direction in the space of haplotype frequencies. -/
@[expose] def scoreDirection (p : Hap → ℝ) : Hap → ℝ :=
  hapVec (theta p * (1 - theta p) / (2 * kappa p)) (-(theta p * (1 - theta p) / (2 * kappa p))) (-(theta p * (1 - theta p) / (2 * kappa p)))
    (theta p * (1 - theta p) / (2 * kappa p))

theorem slope_combination (p : Hap → ℝ) (g : Cell) : ∑ a, scoreCoef p a * slope p (direction a) g = slope p (scoreDirection p) g := by
  have hd (h : Hap) : ∑ a, scoreCoef p a * direction a h = scoreDirection p h := by
    obtain ⟨i, j⟩ := h
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, scoreCoef, direction, scoreDirection, hapVec]
  unfold slope
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [← hd h, ← hd k, sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  · simp

theorem influence_eq {p : Hap → ℝ} (hp : InteriorSimplex p) (g : Cell) : slope p (scoreDirection p) g / cellProb p g = influence p g := by
  obtain ⟨a0, a1, a2, a3, hs⟩ := four_pos hp
  have hκ := kappa_pos hp
  obtain ⟨s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ := slope_cells p (scoreDirection p)
  have d00 : scoreDirection p (0, 0) = theta p * (1 - theta p) / (2 * kappa p) := by simp [scoreDirection, hapVec]
  have d01 : scoreDirection p (0, 1) = -(theta p * (1 - theta p) / (2 * kappa p)) := by simp [scoreDirection, hapVec]
  have d10 : scoreDirection p (1, 0) = -(theta p * (1 - theta p) / (2 * kappa p)) := by simp [scoreDirection, hapVec]
  have d11 : scoreDirection p (1, 1) = theta p * (1 - theta p) / (2 * kappa p) := by simp [scoreDirection, hapVec]
  have h00 : hapScore p (0, 0) = theta p * (1 - theta p) / (kappa p * p (0, 0)) := by simp [hapScore, hapVec]
  have h01 : hapScore p (0, 1) = -(theta p * (1 - theta p) / (kappa p * p (0, 1))) := by simp [hapScore, hapVec]
  have h10 : hapScore p (1, 0) = -(theta p * (1 - theta p) / (kappa p * p (1, 0))) := by simp [hapScore, hapVec]
  have h11 : hapScore p (1, 1) = theta p * (1 - theta p) / (kappa p * p (1, 1)) := by simp [hapScore, hapVec]
  have hZ : 0 < p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0) := by positivity
  obtain ⟨i, j⟩ := g
  fin_cases i <;> fin_cases j
  · change slope p (scoreDirection p) (0, 0) / cellProb p (0, 0) = hapScore p (0, 0)
    rw [s00, d00, h00, prob_00]; field_simp
  · change slope p (scoreDirection p) (0, 1) / cellProb p (0, 1) = (hapScore p (0, 0) + hapScore p (0, 1)) / 2
    rw [s01, d00, d01, h00, h01, prob_01]; field_simp
  · change slope p (scoreDirection p) (0, 2) / cellProb p (0, 2) = hapScore p (0, 1)
    rw [s02, d01, h01, prob_02]; field_simp
  · change slope p (scoreDirection p) (1, 0) / cellProb p (1, 0) = (hapScore p (0, 0) + hapScore p (1, 0)) / 2
    rw [s10, d00, d10, h00, h10, prob_10]; field_simp
  · change slope p (scoreDirection p) (1, 1) / cellProb p (1, 1) =
      theta p * (1 - theta p) * (2 * (p (0, 0) + p (1, 1)) - 1) / (2 * (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) * kappa p)
    obtain ⟨ε, hε⟩ : ∃ ε, ε = theta p * (1 - theta p) / (2 * kappa p) := ⟨_, rfl⟩
    have h2 : theta p * (1 - theta p) = 2 * kappa p * ε := by rw [hε]; field_simp
    rw [s11, d00, d01, d10, d11, prob_11, div_eq_div_iff (by positivity) (by positivity), ← hε, h2]
    linear_combination (-4 * (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) * kappa p * ε) * hs
  · change slope p (scoreDirection p) (1, 2) / cellProb p (1, 2) = (hapScore p (0, 1) + hapScore p (1, 1)) / 2
    rw [s12, d01, d11, h01, h11, prob_12]; field_simp
  · change slope p (scoreDirection p) (2, 0) / cellProb p (2, 0) = hapScore p (1, 0)
    rw [s20, d10, h10, prob_20]; field_simp
  · change slope p (scoreDirection p) (2, 1) / cellProb p (2, 1) = (hapScore p (1, 0) + hapScore p (1, 1)) / 2
    rw [s21, d10, d11, h10, h11, prob_21]; field_simp
  · change slope p (scoreDirection p) (2, 2) / cellProb p (2, 2) = hapScore p (1, 1)
    rw [s22, d11, h11, prob_22]; field_simp

theorem consistency_algebra {a b c e t Z k da db dc de : ℝ} (hs : a + b + (c + e) = 1) (hd : da + db + (dc + de) = 0)
    (hk : k = (1 - (a + e)) * (1 - t) + (a + e) * t) (hk0 : k ≠ 0) (hZ : Z ≠ 0) :
    ((1 - t) * (a * (2 * e * de + 2 * (db * e + b * de) / 2 + 2 * (dc * e + c * de) / 2 + 2 * (da * e + a * de + db * c + b * dc) * t / 2) +
          e * (2 * a * da + 2 * (da * b + a * db) / 2 + 2 * (da * c + a * dc) / 2 + 2 * (da * e + a * de + db * c + b * dc) * t / 2)) -
        t * (b * (2 * c * dc + 2 * (da * c + a * dc) / 2 + 2 * (dc * e + c * de) / 2 + 2 * (da * e + a * de + db * c + b * dc) * (1 - t) / 2) +
          c * (2 * b * db + 2 * (da * b + a * db) / 2 + 2 * (db * e + b * de) / 2 + 2 * (da * e + a * de + db * c + b * dc) * (1 - t) / 2))) / (Z * k) =
      ((1 - t) * (da * e + a * de) - t * (db * c + b * dc)) / Z := by
  rw [div_eq_div_iff (mul_ne_zero hZ hk0) hZ, hk]
  have hb : b = 1 - a - c - e := by linarith
  have hdb : db = -da - dc - de := by linarith
  rw [hb, hdb]
  ring

/-- The influence weights reproduce the change of `θ` in every direction. -/
theorem influence_consistent {p : Hap → ℝ} (hp : InteriorSimplex p) (δ : Hap → ℝ) (hδ : ∑ h, δ h = 0) : ∑ g, slope p δ g * influence p g = thetaSlope p δ := by
  obtain ⟨a0, a1, a2, a3, hs⟩ := four_pos hp
  have hκ := kappa_pos hp
  have hZ : 0 < p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0) := by positivity
  obtain ⟨q00, q01, q10, q11⟩ := hapScore_eq hp
  obtain ⟨s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ := slope_cells p δ
  rw [sum_haps] at hδ
  have w := weight_sum (x00 := slope p δ (0, 0)) (x01 := slope p δ (0, 1)) (x02 := slope p δ (0, 2)) (x10 := slope p δ (1, 0)) (x11 := slope p δ (1, 1))
    (x12 := slope p δ (1, 2)) (x20 := slope p δ (2, 0)) (x21 := slope p δ (2, 1)) (x22 := slope p δ (2, 2)) (t := theta p) hs hZ.ne' hκ.ne'
  have e : ∑ g, slope p δ g * influence p g = hapScore p (0, 0) * slope p δ (0, 0) + (hapScore p (0, 0) + hapScore p (0, 1)) / 2 * slope p δ (0, 1) +
      hapScore p (0, 1) * slope p δ (0, 2) + ((hapScore p (0, 0) + hapScore p (1, 0)) / 2 * slope p δ (1, 0) +
        theta p * (1 - theta p) * (2 * (p (0, 0) + p (1, 1)) - 1) / (2 * (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) * kappa p) * slope p δ (1, 1) +
        (hapScore p (0, 1) + hapScore p (1, 1)) / 2 * slope p δ (1, 2)) +
      (hapScore p (1, 0) * slope p δ (2, 0) + (hapScore p (1, 0) + hapScore p (1, 1)) / 2 * slope p δ (2, 1) + hapScore p (1, 1) * slope p δ (2, 2)) := by
    simp_rw [mul_comm (slope p δ _)]
    rw [sum_cells]
    rfl
  rw [e, q00, q01, q10, q11, w, s00, s01, s02, s10, s11, s12, s20, s21, s22]
  exact consistency_algebra hs hδ rfl hκ.ne' hZ.ne'

theorem direction_sum (a : Fin 3) : ∑ h, direction a h = 0 := by
  rw [sum_haps]
  fin_cases a <;> simp [direction, hapVec]

/-- The matrix of the scores. -/
@[expose] def scores (p : Hap → ℝ) : Matrix (Fin 3) Cell ℝ := of fun a g => slope p (direction a) g / cellProb p g

theorem fisherInfo_eq {p : Hap → ℝ} (hp : InteriorSimplex p) : fisherInfo p = scores p * diagonal (cellProb p) * (scores p)ᵀ := by
  ext a b
  rw [mul_apply]
  simp only [fisherInfo, of_apply, scores, mul_diagonal, transpose_apply, gradient_log hp]
  exact sum_congr rfl fun g _ => by ring

theorem fisherInfo_posDef {p : Hap → ℝ} (hp : InteriorSimplex p) : (fisherInfo p).PosDef := by
  obtain ⟨a0, a1, a2, _, _⟩ := four_pos hp
  rw [fisherInfo_eq hp]
  have hD : (diagonal (cellProb p)).PosDef := PosDef.diagonal fun g => cell_mass_pos hp g
  have hinj : Function.Injective (scores p).vecMul := by
    intro u v h
    have corner (w : Fin 3 → ℝ) (g : Cell) : (w ᵥ* scores p) g = ∑ a, w a * (slope p (direction a) g / cellProb p g) := rfl
    have e (g : Cell) : ∑ a, u a * (slope p (direction a) g / cellProb p g) = ∑ a, v a * (slope p (direction a) g / cellProb p g) := by
      rw [← corner, ← corner]
      exact congrFun h g
    have e0 := e (0, 0)
    have e1 := e (0, 2)
    have e2 := e (2, 0)
    simp only [Fin.sum_univ_three, (slope_cells p _).1, (slope_cells p _).2.2.1, (slope_cells p _).2.2.2.2.2.2.1, prob_00, prob_02, prob_20] at e0 e1 e2
    simp [direction, hapVec] at e0 e1 e2
    funext a
    fin_cases a
    · exact e0.resolve_right (by positivity)
    · exact e1.resolve_right (by positivity)
    · exact e2.resolve_right (by positivity)
  simpa only [conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same hinj

theorem fisher_solve {p : Hap → ℝ} (hp : InteriorSimplex p) : fisherInfo p *ᵥ scoreCoef p = gradient theta p := by
  funext a
  rw [gradient_theta hp, ← influence_consistent hp _ (direction_sum a)]
  change ∑ b, fisherInfo p a b * scoreCoef p b = _
  simp only [fisherInfo, of_apply, gradient_log hp, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  have hP := (cell_mass_pos hp g).ne'
  rw [← influence_eq hp, ← slope_combination, sum_div, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  field_simp

theorem fisher_value {p : Hap → ℝ} (hp : InteriorSimplex p) :
    gradient theta p ⬝ᵥ ((fisherInfo p)⁻¹ *ᵥ gradient theta p) = gradient theta p ⬝ᵥ scoreCoef p := by
  have hu : IsUnit (fisherInfo p).det := (isUnit_iff_isUnit_det _).mp (fisherInfo_posDef hp).isUnit
  rw [← fisher_solve hp, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

/-- The influence of one individual has mean `0` and variance `∇θᵀ I⁻¹ ∇θ`. -/
theorem influence_moments {p : Hap → ℝ} (hp : InteriorSimplex p) :
    ∑ g, cellProb p g * influence p g = 0 ∧ ∑ g, cellProb p g * influence p g ^ 2 = gradient theta p ⬝ᵥ ((fisherInfo p)⁻¹ *ᵥ gradient theta p) := by
  have cancel (g : Cell) : cellProb p g * influence p g = slope p (scoreDirection p) g := by
    rw [← influence_eq hp, mul_div_cancel₀ _ (cell_mass_pos hp g).ne']
  constructor
  · simp_rw [cancel]
    obtain ⟨s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ := slope_cells p (scoreDirection p)
    obtain ⟨_, _, _, _, hs⟩ := four_pos hp
    rw [sum_cells, s00, s01, s02, s10, s11, s12, s20, s21, s22]
    simp [scoreDirection, hapVec]
    ring
  · rw [fisher_value hp]
    simp_rw [sq, ← mul_assoc, cancel, ← slope_combination, sum_mul]
    rw [sum_comm]
    change _ = ∑ a, gradient theta p a * scoreCoef p a
    refine sum_congr rfl fun a _ => ?_
    rw [gradient_theta hp, ← influence_consistent hp _ (direction_sum a), sum_mul]
    exact sum_congr rfl fun g _ => by ring

end Likelihood

open Likelihood in
theorem thm5A_fisher_closed_form_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (u : ℝ) (hu : u = p (0, 0) + p (1, 1)) :
    gradient theta p ⬝ᵥ ((fisherInfo p)⁻¹ *ᵥ gradient theta p) =
      theta p ^ 2 * (1 - theta p) ^ 2 * (∑ h, 1 / p h) / (2 * ((1 - u) * (1 - theta p) + u * theta p)) := by
  obtain ⟨a0, a1, a2, a3, hs⟩ := four_pos hp
  obtain ⟨hA, hB⟩ := products hp
  obtain ⟨t0, t1⟩ := theta_mem hp
  have hκ := kappa_pos hp
  have hZ : 0 < p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0) := by positivity
  rw [fisher_value hp, hu]
  change _ = theta p ^ 2 * (1 - theta p) ^ 2 * (∑ h, 1 / p h) / (2 * kappa p)
  have h1 : gradient theta p ⬝ᵥ scoreCoef p = thetaSlope p (scoreDirection p) := by
    change ∑ a, gradient theta p a * scoreCoef p a = _
    simp only [Fin.sum_univ_three, gradient_theta hp]
    unfold thetaSlope
    simp [direction, scoreCoef, scoreDirection, hapVec]
    field_simp
    ring
  have h2 : theta p * (1 - theta p) * ∑ h, 1 / p h = ((1 - theta p) * (p (0, 0) + p (1, 1)) + theta p * (p (0, 1) + p (1, 0))) / (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) := by
    have e1 : 1 / p (0, 0) + 1 / p (1, 1) = (p (0, 0) + p (1, 1)) / (theta p * (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0))) := by
      rw [← hA]
      field_simp
      ring
    have e2 : 1 / p (0, 1) + 1 / p (1, 0) = (p (0, 1) + p (1, 0)) / ((1 - theta p) * (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0))) := by
      rw [← hB]
      field_simp
      ring
    have t1' : 0 < 1 - theta p := by linarith
    rw [sum_haps, show 1 / p (0, 0) + 1 / p (0, 1) + (1 / p (1, 0) + 1 / p (1, 1)) = (1 / p (0, 0) + 1 / p (1, 1)) + (1 / p (0, 1) + 1 / p (1, 0)) by ring, e1, e2]
    generalize p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0) = Z at *
    field_simp
  rw [h1, show theta p ^ 2 * (1 - theta p) ^ 2 * (∑ h, 1 / p h) / (2 * kappa p) = theta p * (1 - theta p) * (theta p * (1 - theta p) * ∑ h, 1 / p h) / (2 * kappa p) by ring, h2]
  unfold thetaSlope
  simp [scoreDirection, hapVec]
  field_simp
  ring

end PhantomEpistasis
