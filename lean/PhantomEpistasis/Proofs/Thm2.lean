-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs.Model
public import PhantomEpistasis.Defs.Population
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Theorems 2A and 2B

Helper lemmas (fiber sums over genotype cells, inner sums over untagged states) followed by the
eight rows `thm2A_W_saturated_proof`, …, `thm2B_wahlund_bound_proof`.
-/

@[expose] public section

namespace PhantomEpistasis

open Finset

namespace Thm2

/-! ## Case splits on haplotypes and cells -/

theorem hap_cases {P : Hap → Prop} (h00 : P (0, 0)) (h01 : P (0, 1)) (h10 : P (1, 0))
    (h11 : P (1, 1)) : ∀ h, P h := by
  rintro ⟨a, b⟩
  fin_cases a <;> fin_cases b
  exacts [h00, h01, h10, h11]

theorem cell_split (g : Cell) : (g.1 = 1 ∨ g.2 = 1) ∨ ∃ k : Hap, g = geno k k := by
  revert g
  decide

theorem geno_diag_ne (k : Hap) : (geno k k).1 ≠ 1 ∧ (geno k k).2 ≠ 1 := by
  revert k
  decide

theorem geno_eq_corner (h h' k : Hap) : geno h h' = geno k k ↔ h = k ∧ h' = k := by
  revert h h' k
  decide

/-! ## Sums over the genotype fibers -/

theorem sum_geno_00 (T : Hap → Hap → ℝ) :
    ∑ h, ∑ h', (if geno h h' = (0, 0) then T h h' else 0) = T (0, 0) (0, 0) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, geno]

theorem sum_geno_01 (T : Hap → Hap → ℝ) :
    ∑ h, ∑ h', (if geno h h' = (0, 1) then T h h' else 0) = T (0, 0) (0, 1) + T (0, 1) (0, 0) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, geno]

theorem sum_geno_02 (T : Hap → Hap → ℝ) :
    ∑ h, ∑ h', (if geno h h' = (0, 2) then T h h' else 0) = T (0, 1) (0, 1) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, geno]

theorem sum_geno_10 (T : Hap → Hap → ℝ) :
    ∑ h, ∑ h', (if geno h h' = (1, 0) then T h h' else 0) = T (0, 0) (1, 0) + T (1, 0) (0, 0) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, geno]

theorem sum_geno_11 (T : Hap → Hap → ℝ) :
    ∑ h, ∑ h', (if geno h h' = (1, 1) then T h h' else 0) =
      T (0, 0) (1, 1) + T (1, 1) (0, 0) + T (0, 1) (1, 0) + T (1, 0) (0, 1) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, geno]
  ring

theorem sum_geno_12 (T : Hap → Hap → ℝ) :
    ∑ h, ∑ h', (if geno h h' = (1, 2) then T h h' else 0) = T (0, 1) (1, 1) + T (1, 1) (0, 1) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, geno]

theorem sum_geno_20 (T : Hap → Hap → ℝ) :
    ∑ h, ∑ h', (if geno h h' = (2, 0) then T h h' else 0) = T (1, 0) (1, 0) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, geno]

theorem sum_geno_21 (T : Hap → Hap → ℝ) :
    ∑ h, ∑ h', (if geno h h' = (2, 1) then T h h' else 0) = T (1, 0) (1, 1) + T (1, 1) (1, 0) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, geno]

theorem sum_geno_22 (T : Hap → Hap → ℝ) :
    ∑ h, ∑ h', (if geno h h' = (2, 2) then T h h' else 0) = T (1, 1) (1, 1) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, geno]

theorem sum_geno_corner (T : Hap → Hap → ℝ) (k : Hap) :
    ∑ h, ∑ h', (if geno h h' = geno k k then T h h' else 0) = T k k := by
  simp [geno_eq_corner, ite_and]

theorem sum_cis (T : Hap → Hap → ℝ) :
    ∑ h, ∑ h', (if IsCis h h' then T h h' else 0) = T (0, 0) (1, 1) + T (1, 1) (0, 0) := by
  simp [IsCis, Fintype.sum_prod_type, Fin.sum_univ_two]

/-! ## Inner sums over the untagged states -/

section Inner

variable {Ω : Type*} [Fintype Ω]

theorem sum4_ite (E : Hap → Hap → Prop) [DecidableRel E] (w : Hap → Ω → Hap → Ω → ℝ) :
    (∑ h, ∑ ω, ∑ h', ∑ ω', if E h h' then w h ω h' ω' else 0) =
      ∑ h, ∑ h', if E h h' then ∑ ω, ∑ ω', w h ω h' ω' else 0 := by
  refine Finset.sum_congr rfl fun h _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  split_ifs <;> simp

variable {p : Hap → ℝ}

theorem inner_prob (law : ChromLaw Ω p) (h h' : Hap) :
    ∑ ω, ∑ ω', law.ν h ω * law.ν h' ω' = p h * p h' := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, law.marg]

theorem inner_add (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (h h' : Hap) :
    ∑ ω, ∑ ω', law.ν h ω * law.ν h' ω' * addValue μ0 x h ω h' ω' =
      p h * p h' * μ0 + (∑ ω, law.ν h ω * x h ω) * p h' + p h * ∑ ω, law.ν h' ω * x h' ω := by
  have e : ∀ ω ω', law.ν h ω * law.ν h' ω' * addValue μ0 x h ω h' ω' =
      law.ν h ω * μ0 * law.ν h' ω' + law.ν h ω * x h ω * law.ν h' ω' +
        law.ν h ω * (law.ν h' ω' * x h' ω') := by
    intro ω ω'
    simp only [addValue]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, law.marg]
  ring

theorem inner_ibd_add (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (k : Hap) :
    ∑ ω, law.ν k ω * addValue μ0 x k ω k ω = p k * μ0 + 2 * ∑ ω, law.ν k ω * x k ω := by
  have e : ∀ ω, law.ν k ω * addValue μ0 x k ω k ω = law.ν k ω * μ0 + 2 * (law.ν k ω * x k ω) := by
    intro ω
    simp only [addValue]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, law.marg]

theorem inner_sq (law : ChromLaw Ω p) (μ0 σ : ℝ) (x : Hap → Ω → ℝ) (k : Hap) :
    ∑ ω, ∑ ω', law.ν k ω * law.ν k ω' * (addValue μ0 x k ω k ω' ^ 2 + σ) =
      p k * p k * (μ0 ^ 2 + σ) + 2 * p k * (∑ ω, law.ν k ω * x k ω ^ 2) +
        4 * μ0 * p k * (∑ ω, law.ν k ω * x k ω) + 2 * (∑ ω, law.ν k ω * x k ω) ^ 2 := by
  have e : ∀ ω ω', law.ν k ω * law.ν k ω' * (addValue μ0 x k ω k ω' ^ 2 + σ) =
      law.ν k ω * (μ0 ^ 2 + σ) * law.ν k ω' + law.ν k ω * x k ω ^ 2 * law.ν k ω' +
        law.ν k ω * (law.ν k ω' * x k ω' ^ 2) + 2 * μ0 * (law.ν k ω * x k ω) * law.ν k ω' +
        2 * μ0 * law.ν k ω * (law.ν k ω' * x k ω') +
        2 * (law.ν k ω * x k ω) * (law.ν k ω' * x k ω') := by
    intro ω ω'
    simp only [addValue]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, law.marg]
  ring

theorem inner_ibd_sq (law : ChromLaw Ω p) (μ0 σ : ℝ) (x : Hap → Ω → ℝ) (k : Hap) :
    ∑ ω, law.ν k ω * (addValue μ0 x k ω k ω ^ 2 + σ) =
      p k * (μ0 ^ 2 + σ) + 4 * μ0 * (∑ ω, law.ν k ω * x k ω) +
        4 * ∑ ω, law.ν k ω * x k ω ^ 2 := by
  have e : ∀ ω, law.ν k ω * (addValue μ0 x k ω k ω ^ 2 + σ) =
      law.ν k ω * (μ0 ^ 2 + σ) + 4 * μ0 * (law.ν k ω * x k ω) + 4 * (law.ν k ω * x k ω ^ 2) := by
    intro ω
    simp only [addValue]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, law.marg]

variable [DecidableEq Ω]

theorem inbred_inner (F : ℝ) (ν : Hap → Ω → ℝ) (f : Hap → Ω → Hap → Ω → ℝ) (h h' : Hap) :
    ∑ ω, ∑ ω', inbredWeight F ν h ω h' ω' * f h ω h' ω' =
      (1 - F) * (∑ ω, ∑ ω', ν h ω * ν h' ω' * f h ω h' ω') +
        if h = h' then F * ∑ ω, ν h ω * f h ω h ω else 0 := by
  have e : ∀ ω ω', inbredWeight F ν h ω h' ω' * f h ω h' ω' =
      (1 - F) * (ν h ω * ν h' ω' * f h ω h' ω') +
        (if h = h' ∧ ω = ω' then F * ν h ω else 0) * f h ω h' ω' := by
    intro ω ω'
    simp only [inbredWeight]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  split_ifs with hh
  · subst hh
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp [ite_mul]
    try ring
  · simp [hh]

theorem inbred_inner_w (F : ℝ) (ν : Hap → Ω → ℝ) (h h' : Hap) :
    ∑ ω, ∑ ω', inbredWeight F ν h ω h' ω' =
      (1 - F) * (∑ ω, ∑ ω', ν h ω * ν h' ω') + if h = h' then F * ∑ ω, ν h ω else 0 := by
  have := inbred_inner F ν (fun _ _ _ _ => 1) h h'
  simpa only [mul_one] using this

/-- On a heterozygous cell the IBD term vanishes: the inbred sums are `(1 − F)` times HWE sums. -/
theorem hetero_num (F : ℝ) (ν : Hap → Ω → ℝ) (f : Hap → Ω → Hap → Ω → ℝ) (g : Cell)
    (hg : g.1 = 1 ∨ g.2 = 1) :
    (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = g then inbredWeight F ν h ω h' ω' * f h ω h' ω' else 0) =
      (1 - F) * ∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = g then ν h ω * ν h' ω' * f h ω h' ω' else 0 := by
  rw [sum4_ite, sum4_ite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  split_ifs with hgeno
  · rw [inbred_inner, ite_eq_right, add_zero]
    rintro rfl
    have := geno_diag_ne h
    rw [hgeno] at this
    tauto
  · simp

theorem hetero_den (F : ℝ) (ν : Hap → Ω → ℝ) (g : Cell) (hg : g.1 = 1 ∨ g.2 = 1) :
    (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = g then inbredWeight F ν h ω h' ω' else 0) =
      (1 - F) * ∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = g then ν h ω * ν h' ω' else 0 := by
  have := hetero_num F ν (fun _ _ _ _ => 1) g hg
  simpa only [mul_one] using this

theorem corner_numI (F : ℝ) (ν : Hap → Ω → ℝ) (f : Hap → Ω → Hap → Ω → ℝ) (k : Hap) :
    (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = geno k k then
        inbredWeight F ν h ω h' ω' * f h ω h' ω' else 0) =
      (1 - F) * (∑ ω, ∑ ω', ν k ω * ν k ω' * f k ω k ω') + F * ∑ ω, ν k ω * f k ω k ω := by
  rw [sum4_ite, sum_geno_corner, inbred_inner, ite_eq_left rfl]

theorem corner_denI (F : ℝ) (ν : Hap → Ω → ℝ) (k : Hap) :
    (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = geno k k then inbredWeight F ν h ω h' ω' else 0) =
      (1 - F) * (∑ ω, ∑ ω', ν k ω * ν k ω') + F * ∑ ω, ν k ω := by
  rw [sum4_ite, sum_geno_corner, inbred_inner_w, ite_eq_left rfl]

end Inner

/-! ## `L_add(θ)` membership -/

theorem pp_pos {p : Hap → ℝ} (hp : InteriorSimplex p) (a b c d : Hap) :
    0 < p a * p b + p c * p d :=
  add_pos (mul_pos (hp.1 a) (hp.1 b)) (mul_pos (hp.1 c) (hp.1 d))

theorem mem_Ladd_iff (θ : ℝ) (μ : Cell → ℝ) :
    μ ∈ Ladd θ ↔ W1 μ = 0 ∧ W2 μ = 0 ∧ W3 μ = 0 ∧ W4 μ = 0 ∧ W5 θ μ = 0 := by
  rw [Ladd, LinearMap.mem_ker]
  change Wvec θ μ = 0 ↔ _
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [Wvec] using congrFun h 0
    · simpa [Wvec] using congrFun h 1
    · simpa [Wvec] using congrFun h 2
    · simpa [Wvec] using congrFun h 3
    · simpa [Wvec] using congrFun h 4
  · rintro ⟨h1, h2, h3, h4, h5⟩
    funext i
    fin_cases i <;> simp [Wvec, h1, h2, h3, h4, h5]

/-- HWE cell means of a model whose cell sums have the chromosome-local additive form lie in
`L_add(θ(p))`. -/
theorem ladd_of_cells (p : Hap → ℝ) (hp : InteriorSimplex p) (μ0 : ℝ) (X : Hap → ℝ)
    (μ : Cell → ℝ)
    (hμ : ∀ g, μ g = (∑ h, ∑ h', if geno h h' = g then
        p h * p h' * μ0 + X h * p h' + p h * X h' else 0) /
      ∑ h, ∑ h', if geno h h' = g then p h * p h' else 0) :
    μ ∈ Ladd (theta p) := by
  have q00 := (hp.1 (0, 0)).ne'
  have q01 := (hp.1 (0, 1)).ne'
  have q10 := (hp.1 (1, 0)).ne'
  have q11 := (hp.1 (1, 1)).ne'
  have hZ : p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0) ≠ 0 :=
    (add_pos (mul_pos (hp.1 _) (hp.1 _)) (mul_pos (hp.1 _) (hp.1 _))).ne'
  have c00 : μ (0, 0) = μ0 + 2 * (X (0, 0) / p (0, 0)) := by
    rw [hμ, sum_geno_00, sum_geno_00]; field_simp; ring
  have c02 : μ (0, 2) = μ0 + 2 * (X (0, 1) / p (0, 1)) := by
    rw [hμ, sum_geno_02, sum_geno_02]; field_simp; ring
  have c20 : μ (2, 0) = μ0 + 2 * (X (1, 0) / p (1, 0)) := by
    rw [hμ, sum_geno_20, sum_geno_20]; field_simp; ring
  have c22 : μ (2, 2) = μ0 + 2 * (X (1, 1) / p (1, 1)) := by
    rw [hμ, sum_geno_22, sum_geno_22]; field_simp; ring
  have c01 : μ (0, 1) = μ0 + X (0, 0) / p (0, 0) + X (0, 1) / p (0, 1) := by
    rw [hμ, sum_geno_01, sum_geno_01]
    rw [div_eq_iff (pp_pos hp (0, 0) (0, 1) (0, 1) (0, 0)).ne']
    field_simp; ring
  have c10 : μ (1, 0) = μ0 + X (0, 0) / p (0, 0) + X (1, 0) / p (1, 0) := by
    rw [hμ, sum_geno_10, sum_geno_10]
    rw [div_eq_iff (pp_pos hp (0, 0) (1, 0) (1, 0) (0, 0)).ne']
    field_simp; ring
  have c12 : μ (1, 2) = μ0 + X (0, 1) / p (0, 1) + X (1, 1) / p (1, 1) := by
    rw [hμ, sum_geno_12, sum_geno_12]
    rw [div_eq_iff (pp_pos hp (0, 1) (1, 1) (1, 1) (0, 1)).ne']
    field_simp; ring
  have c21 : μ (2, 1) = μ0 + X (1, 0) / p (1, 0) + X (1, 1) / p (1, 1) := by
    rw [hμ, sum_geno_21, sum_geno_21]
    rw [div_eq_iff (pp_pos hp (1, 0) (1, 1) (1, 1) (1, 0)).ne']
    field_simp; ring
  have c11 : μ (1, 1) = μ0 + theta p * (X (0, 0) / p (0, 0) + X (1, 1) / p (1, 1)) +
      (1 - theta p) * (X (0, 1) / p (0, 1) + X (1, 0) / p (1, 0)) := by
    rw [hμ, sum_geno_11, sum_geno_11, theta]
    rw [div_eq_iff (add_pos (add_pos (pp_pos hp (0, 0) (1, 1) (1, 1) (0, 0))
      (mul_pos (hp.1 (0, 1)) (hp.1 (1, 0)))) (mul_pos (hp.1 (1, 0)) (hp.1 (0, 1)))).ne']
    field_simp; ring
  rw [mem_Ladd_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [W1, c00, c01, c02]; ring
  · rw [W2, c00, c10, c20]; ring
  · rw [W3, c02, c12, c22]; ring
  · rw [W4, c20, c21, c22]; ring
  · rw [W5, c11, c00, c22, c02, c20]; ring

/-! ## Wahlund mixtures -/

theorem cellProb_00 (p : Hap → ℝ) : cellProb p (0, 0) = p (0, 0) * p (0, 0) := by
  rw [cellProb, sum_geno_00]

theorem cellProb_01 (p : Hap → ℝ) :
    cellProb p (0, 1) = p (0, 0) * p (0, 1) + p (0, 1) * p (0, 0) := by
  rw [cellProb, sum_geno_01]

theorem cellProb_02 (p : Hap → ℝ) : cellProb p (0, 2) = p (0, 1) * p (0, 1) := by
  rw [cellProb, sum_geno_02]

theorem Lmat_row_norm (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∀ i : Fin 5, ∑ g, |Lmat θ i g| = if i = 4 then 2 else 4 := by
  have a1 : |θ / 2| = θ / 2 := abs_of_nonneg (by linarith)
  have a2 : |(1 - θ) / 2| = (1 - θ) / 2 := abs_of_nonneg (by linarith)
  intro i
  simp only [Lmat, LinearMap.toMatrix'_apply]
  fin_cases i <;>
    simp [Lmap, Wvec, W1, W2, W3, W4, W5, Fintype.sum_prod_type, Fin.sum_univ_three,
      Pi.single_apply, a1, a2] <;> norm_num
  ring

variable {S : Type*} [Fintype S]

theorem mix_dev_bound (π : S → ℝ) (ps : S → Hap → ℝ) (m0 : S → ℝ) (hπ1 : ∑ s, π s = 1)
    (hP : ∀ g, 0 < ∑ s, π s * cellProb (ps s) g) (M Δ : ℝ)
    (hM : ∀ s, |m0 s - ∑ s', π s' * m0 s'| ≤ M) (hΔ : ∀ g, tvDist (mixPost π ps g) π ≤ Δ)
    (g : Cell) : |mixCellMean π ps m0 g - ∑ s', π s' * m0 s'| ≤ 2 * M * Δ := by
  have hM0 : 0 ≤ M := by
    obtain ⟨s⟩ : Nonempty S := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      simp at hπ1
    exact le_trans (abs_nonneg _) (hM s)
  have hD := (hP g).ne'
  have hpost1 : ∑ s, mixPost π ps g s = 1 := by
    simp only [mixPost]
    rw [← Finset.sum_div, div_self hD]
  have hmean : mixCellMean π ps m0 g = ∑ s, mixPost π ps g s * m0 s := by
    simp only [mixCellMean, mixPost]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hrepr : mixCellMean π ps m0 g - ∑ s', π s' * m0 s' =
      ∑ s, (mixPost π ps g s - π s) * (m0 s - ∑ s', π s' * m0 s') := by
    rw [hmean]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpost1, hπ1]
    ring
  rw [hrepr]
  calc |∑ s, (mixPost π ps g s - π s) * (m0 s - ∑ s', π s' * m0 s')|
      ≤ ∑ s, |(mixPost π ps g s - π s) * (m0 s - ∑ s', π s' * m0 s')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s, |mixPost π ps g s - π s| * |m0 s - ∑ s', π s' * m0 s'| := by
        simp only [abs_mul]
    _ ≤ ∑ s, |mixPost π ps g s - π s| * M :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hM s) (abs_nonneg _)
    _ = 2 * tvDist (mixPost π ps g) π * M := by
        rw [← Finset.sum_mul, tvDist]
        ring
    _ ≤ 2 * Δ * M := by
        have := hΔ g
        nlinarith
    _ = 2 * M * Δ := by ring

end Thm2

open Thm2

/-! ## Theorem 2A -/

theorem thm2A_W_saturated_proof (θ μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD : ℝ) (μ : Cell → ℝ)
    (hμ : μ = saturated μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD) :
    W1 μ = 2 * δ2 ∧ W2 μ = 2 * δ1 ∧ W3 μ = 2 * δ1 + 4 * βDA ∧ W4 μ = 2 * δ2 + 4 * βAD ∧
      W5 θ μ = δ1 + δ2 + βAA * (1 - 2 * θ) + βAD + βDA + βDD := by
  subst hμ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [W1, W2, W3, W4, W5, saturated] <;> ring

theorem thm2A_W5tilde_proof (θ μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD : ℝ) :
    W5tilde θ (saturated μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD) = βAA * (1 - 2 * θ) + βDD ∧
      ∀ μ ∈ Ladd θ, W5tilde θ μ = 0 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ :=
      thm2A_W_saturated_proof θ μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD _ rfl
    rw [W5tilde, h1, h2, h3, h4, h5]
    ring
  · intro μ hμ
    obtain ⟨h1, h2, h3, h4, h5⟩ := (mem_Ladd_iff θ μ).mp hμ
    rw [W5tilde, h1, h2, h3, h4, h5]
    ring

theorem thm2A_pure_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (μ0 α1 α2 βAA : ℝ) (μ : Cell → ℝ)
    (hμ : μ = saturated μ0 α1 α2 0 0 βAA 0 0 0) :
    W1 μ = 0 ∧ W2 μ = 0 ∧ W3 μ = 0 ∧ W4 μ = 0 ∧ W5 (theta p) μ = W5tilde (theta p) μ ∧
      W5 (theta p) μ = βAA * (1 - 2 * theta p) ∧
      W5 (theta p) μ = -βAA * LD p / (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) ∧
      (LD p = 0 ↔ theta p = 1 / 2) ∧ (LD p = 0 → μ ∈ Ladd (1 / 2)) ∧
      (LD p ≠ 0 → βAA ≠ 0 → μ ∉ Ladd (theta p)) := by
  have hZ : 0 < p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0) :=
    add_pos (mul_pos (hp.1 _) (hp.1 _)) (mul_pos (hp.1 _) (hp.1 _))
  have hZ' := hZ.ne'
  have hsat := fun θ => thm2A_W_saturated_proof θ μ0 α1 α2 0 0 βAA 0 0 0 μ hμ
  obtain ⟨h1, h2, h3, h4, h5⟩ := hsat (theta p)
  have h1' : W1 μ = 0 := by rw [h1]; ring
  have h2' : W2 μ = 0 := by rw [h2]; ring
  have h3' : W3 μ = 0 := by rw [h3]; ring
  have h4' : W4 μ = 0 := by rw [h4]; ring
  have h5' : W5 (theta p) μ = βAA * (1 - 2 * theta p) := by rw [h5]; ring
  have hθ : 1 - 2 * theta p = -LD p / (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) := by
    unfold theta LD
    field_simp
    ring
  have hLD : LD p = 0 ↔ theta p = 1 / 2 := by
    unfold theta LD
    rw [div_eq_iff hZ']
    constructor <;> intro h <;> linarith
  refine ⟨h1', h2', h3', h4', ?_, h5', ?_, hLD, ?_, ?_⟩
  · rw [W5tilde, h1', h2', h3', h4']
    ring
  · rw [h5', hθ]
    ring
  · intro _
    obtain ⟨-, -, -, -, g5⟩ := hsat (1 / 2)
    exact (mem_Ladd_iff _ _).mpr ⟨h1', h2', h3', h4', by rw [g5]; ring⟩
  · intro hD hβ hmem
    have h5z := ((mem_Ladd_iff _ _).mp hmem).2.2.2.2
    rw [h5', hθ] at h5z
    exact mul_ne_zero hβ (div_ne_zero (neg_ne_zero.mpr hD) hZ') h5z

/-! ## Theorem 2B -/

theorem thm2B_inbreeding_invariance_proof (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (F : ℝ)
    (hF0 : 0 ≤ F) (hF1 : F < 1) :
    inbredCellMean F law.ν (addValue μ0 x) = cellMean law.ν (addValue μ0 x) ∧
      (∑ h, ∑ ω, ∑ h', ∑ ω', if IsCis h h' then inbredWeight F (tagLaw p) h ω h' ω' else 0) /
          (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = (1, 1) then inbredWeight F (tagLaw p) h ω h' ω'
            else 0) = theta p ∧
      inbredCellMean F law.ν (addValue μ0 x) ∈ Ladd (theta p) := by
  have hF : 1 - F ≠ 0 := (sub_pos.mpr hF1).ne'
  have hmean : inbredCellMean F law.ν (addValue μ0 x) = cellMean law.ν (addValue μ0 x) := by
    funext g
    rcases cell_split g with hg | ⟨k, rfl⟩
    · simp only [inbredCellMean, cellMean, condExp, probEv]
      rw [hetero_num F law.ν _ g hg, hetero_den F law.ν g hg, mul_div_mul_left _ _ hF]
    · simp only [inbredCellMean, cellMean, condExp, probEv]
      rw [corner_numI, corner_denI, sum4_ite, sum4_ite, sum_geno_corner, sum_geno_corner,
        inner_add, inner_ibd_add, inner_prob, law.marg]
      have hk := hp.1 k
      have hc : 0 < (1 - F) * p k + F := by nlinarith
      have hd1 : (1 - F) * (p k * p k) + F * p k ≠ 0 := by nlinarith
      have hd2 : p k * p k ≠ 0 := by positivity
      rw [div_eq_div_iff hd1 hd2]
      ring
  refine ⟨hmean, ?_, ?_⟩
  · have key : ∀ h h' : Hap, h ≠ h' →
        ∑ ω : Unit, ∑ ω' : Unit, inbredWeight F (tagLaw p) h ω h' ω' = (1 - F) * (p h * p h') := by
      intro h h' hne
      rw [inbred_inner_w, ite_eq_right hne, add_zero]
      simp [tagLaw]
    rw [sum4_ite, sum4_ite, sum_cis, sum_geno_11, key (0, 0) (1, 1) (by decide),
      key (1, 1) (0, 0) (by decide), key (0, 1) (1, 0) (by decide), key (1, 0) (0, 1) (by decide)]
    have hZ := (pp_pos hp (0, 0) (1, 1) (0, 1) (1, 0)).ne'
    have hd : (1 - F) * (p (0, 0) * p (1, 1)) + (1 - F) * (p (1, 1) * p (0, 0)) +
        (1 - F) * (p (0, 1) * p (1, 0)) + (1 - F) * (p (1, 0) * p (0, 1)) ≠ 0 := by
      have e : (1 - F) * (p (0, 0) * p (1, 1)) + (1 - F) * (p (1, 1) * p (0, 0)) +
          (1 - F) * (p (0, 1) * p (1, 0)) + (1 - F) * (p (1, 0) * p (0, 1)) =
          2 * (1 - F) * (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) := by ring
      rw [e]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hF) hZ
    rw [theta, div_eq_div_iff hd hZ]
    ring
  · rw [hmean]
    exact ladd_of_cells p hp μ0 (fun h => ∑ ω, law.ν h ω * x h ω) _ fun g => by
      simp only [cellMean, condExp, probEv]
      rw [sum4_ite, sum4_ite]
      simp only [inner_add, inner_prob]

theorem thm2B_em_fixed_point_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (F : ℝ)
    (hF0 : ∀ h, -p h / (1 - p h) ≤ F) (hF1 : F < 1) :
    (∀ h, 0 ≤ (1 - F) * p h ^ 2 + F * p h) ∧ emStep (inbredCellProb F p) (theta p) = p := by
  obtain ⟨hpos, hsum⟩ := hp
  have hsum' : p (0, 0) + p (0, 1) + p (1, 0) + p (1, 1) = 1 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hsum
    linarith
  have hlt : ∀ h, p h < 1 := hap_cases
    (by linarith [hpos (0, 1), hpos (1, 0), hpos (1, 1)])
    (by linarith [hpos (0, 0), hpos (1, 0), hpos (1, 1)])
    (by linarith [hpos (0, 0), hpos (0, 1), hpos (1, 1)])
    (by linarith [hpos (0, 0), hpos (0, 1), hpos (1, 0)])
  refine ⟨fun h => ?_, ?_⟩
  · have h1 : 0 < 1 - p h := by linarith [hlt h]
    have hF := hF0 h
    rw [div_le_iff₀ h1] at hF
    have e : (1 - F) * p h ^ 2 + F * p h = p h * (p h + F * (1 - p h)) := by ring
    rw [e]
    exact mul_nonneg (hpos h).le (by linarith)
  · have hZ : p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0) ≠ 0 :=
      (add_pos (mul_pos (hpos _) (hpos _)) (mul_pos (hpos _) (hpos _))).ne'
    have c00 : inbredCellProb F p (0, 0) = (1 - F) * (p (0, 0) * p (0, 0)) + F * p (0, 0) := by
      rw [inbredCellProb, sum_geno_00]; simp
    have c02 : inbredCellProb F p (0, 2) = (1 - F) * (p (0, 1) * p (0, 1)) + F * p (0, 1) := by
      rw [inbredCellProb, sum_geno_02]; simp
    have c20 : inbredCellProb F p (2, 0) = (1 - F) * (p (1, 0) * p (1, 0)) + F * p (1, 0) := by
      rw [inbredCellProb, sum_geno_20]; simp
    have c22 : inbredCellProb F p (2, 2) = (1 - F) * (p (1, 1) * p (1, 1)) + F * p (1, 1) := by
      rw [inbredCellProb, sum_geno_22]; simp
    have c01 : inbredCellProb F p (0, 1) = 2 * (1 - F) * (p (0, 0) * p (0, 1)) := by
      rw [inbredCellProb, sum_geno_01]; simp; try ring
    have c10 : inbredCellProb F p (1, 0) = 2 * (1 - F) * (p (0, 0) * p (1, 0)) := by
      rw [inbredCellProb, sum_geno_10]; simp; try ring
    have c12 : inbredCellProb F p (1, 2) = 2 * (1 - F) * (p (0, 1) * p (1, 1)) := by
      rw [inbredCellProb, sum_geno_12]; simp; try ring
    have c21 : inbredCellProb F p (2, 1) = 2 * (1 - F) * (p (1, 0) * p (1, 1)) := by
      rw [inbredCellProb, sum_geno_21]; simp; try ring
    have c11 : inbredCellProb F p (1, 1) =
        2 * (1 - F) * (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) := by
      rw [inbredCellProb, sum_geno_11]; simp; try ring
    have t1 : inbredCellProb F p (1, 1) * theta p = 2 * (1 - F) * (p (0, 0) * p (1, 1)) := by
      rw [c11, theta]; field_simp
    have t2 : inbredCellProb F p (1, 1) * (1 - theta p) = 2 * (1 - F) * (p (0, 1) * p (1, 0)) := by
      rw [c11, theta]; field_simp; ring
    refine funext (hap_cases ?_ ?_ ?_ ?_)
    · rw [emStep, ite_eq_left rfl, t1, c00, c01, c10]
      linear_combination (1 - F) * p (0, 0) * hsum'
    · rw [emStep, ite_eq_right (by decide), ite_eq_left rfl, t2, c02, c01, c12]
      linear_combination (1 - F) * p (0, 1) * hsum'
    · rw [emStep, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, t2, c20,
        c10, c21]
      linear_combination (1 - F) * p (1, 0) * hsum'
    · rw [emStep, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), t1,
        c22, c12, c21]
      linear_combination (1 - F) * p (1, 1) * hsum'

theorem thm2B_inbred_corner_variance_proof (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (σε2 F : ℝ)
    (hF0 : 0 ≤ F) (hF1 : F < 1) (h : Hap) (v : ℝ)
    (hv : v = (∑ ω, law.ν h ω * x h ω ^ 2) / p h - ((∑ ω, law.ν h ω * x h ω) / p h) ^ 2) :
    inbredCellVar F law.ν (addValue μ0 x) σε2 (geno h h) =
      σε2 + 2 * (1 + F / ((1 - F) * p h + F)) * v := by
  simp only [inbredCellVar, inbredCellMean]
  rw [corner_numI, corner_numI, corner_denI, inner_sq, inner_ibd_sq, inner_add, inner_ibd_add,
    inner_prob, law.marg]
  have hk := hp.1 h
  have hk' := hk.ne'
  have hc : 0 < (1 - F) * p h + F := by nlinarith
  have hc' := hc.ne'
  have hd1 : (1 - F) * (p h * p h) + F * p h ≠ 0 := by nlinarith
  subst hv
  field_simp
  ring

theorem thm2B_wahlund_bound_proof {S : Type*} [Fintype S] (π : S → ℝ) (ps : S → Hap → ℝ)
    (m0 : S → ℝ)
    (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hps : ∀ s, Simplex (ps s))
    (hP : ∀ g, 0 < ∑ s, π s * cellProb (ps s) g) (M Δ : ℝ)
    (hM : ∀ s, |m0 s - ∑ s', π s' * m0 s'| ≤ M) (hΔ : ∀ g, tvDist (mixPost π ps g) π ≤ Δ)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∀ i : Fin 5, ∑ g, |Lmat θ i g| = if i = 4 then 2 else 4) ∧
      |W1 (mixCellMean π ps m0)| ≤ 2 * 4 * M * Δ ∧ |W2 (mixCellMean π ps m0)| ≤ 2 * 4 * M * Δ ∧
      |W3 (mixCellMean π ps m0)| ≤ 2 * 4 * M * Δ ∧ |W4 (mixCellMean π ps m0)| ≤ 2 * 4 * M * Δ ∧
      |W5 θ (mixCellMean π ps m0)| ≤ 2 * 2 * M * Δ := by
  refine ⟨Lmat_row_norm θ hθ0 hθ1, ?_⟩
  have key := mix_dev_bound π ps m0 hπ1 hP M Δ hM hΔ
  set B := 2 * M * Δ
  set mbar := ∑ s', π s' * m0 s'
  set μ := mixCellMean π ps m0
  have e : ∀ g, -B ≤ μ g - mbar ∧ μ g - mbar ≤ B := fun g => abs_le.mp (key g)
  have hθe : ∀ g, -(θ * B) ≤ θ * (μ g - mbar) ∧ θ * (μ g - mbar) ≤ θ * B := fun g =>
    ⟨by nlinarith [(e g).1], mul_le_mul_of_nonneg_left (e g).2 hθ0⟩
  have hθ' : 0 ≤ 1 - θ := by linarith
  have hθe' : ∀ g, -((1 - θ) * B) ≤ (1 - θ) * (μ g - mbar) ∧
      (1 - θ) * (μ g - mbar) ≤ (1 - θ) * B := fun g =>
    ⟨by nlinarith [(e g).1], mul_le_mul_of_nonneg_left (e g).2 hθ'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_le, W1]
    have := e (0, 0); have := e (0, 1); have := e (0, 2)
    constructor <;> linarith
  · rw [abs_le, W2]
    have := e (0, 0); have := e (1, 0); have := e (2, 0)
    constructor <;> linarith
  · rw [abs_le, W3]
    have := e (0, 2); have := e (1, 2); have := e (2, 2)
    constructor <;> linarith
  · rw [abs_le, W4]
    have := e (2, 0); have := e (2, 1); have := e (2, 2)
    constructor <;> linarith
  · rw [abs_le, W5]
    have := e (1, 1)
    have := hθe (0, 0); have := hθe (2, 2); have := hθe' (0, 2); have := hθe' (2, 0)
    constructor <;> linarith

theorem thm2B_wahlund_example_proof :
    freq1 (hapVec (3 / 8) (1 / 8) (1 / 8) (3 / 8)) = 1 / 2 ∧
      freq2 (hapVec (3 / 8) (1 / 8) (1 / 8) (3 / 8)) = 1 / 2 ∧
      freq1 (hapVec (1 / 4) (1 / 4) (1 / 4) (1 / 4)) = 1 / 2 ∧
      freq2 (hapVec (1 / 4) (1 / 4) (1 / 4) (1 / 4)) = 1 / 2 ∧
      W1 (mixCellMean (fun _ : Fin 2 => (1 / 2 : ℝ))
        ![hapVec (3 / 8) (1 / 8) (1 / 8) (3 / 8), hapVec (1 / 4) (1 / 4) (1 / 4) (1 / 4)]
        ![1, -1]) = -32 / 455 := by
  refine ⟨by norm_num [freq1, hapVec], by norm_num [freq2, hapVec], by norm_num [freq1, hapVec],
    by norm_num [freq2, hapVec], ?_⟩
  simp only [W1, mixCellMean, Fin.sum_univ_two, cellProb_00, cellProb_01, cellProb_02]
  norm_num [hapVec]

end PhantomEpistasis
