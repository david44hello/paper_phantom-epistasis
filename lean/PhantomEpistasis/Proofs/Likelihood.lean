-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs
public import PhantomEpistasis.Proofs.Projection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The maximum-likelihood estimate from unphased genotype counts

The likelihood has a maximizer. With no empty cell the maximizer is interior and a fixed point of the EM step, because an EM step increases the
log-likelihood by at least a relative entropy. For every vector of counts, the squared distance of a maximizer from the true frequencies is at most four times
the chi-square distance of the observed cell frequencies from their expected values. -/

public noncomputable section

namespace PhantomEpistasis

open Finset

namespace Likelihood

/-! ## Closed forms of the cell probabilities -/

theorem prob_00 (p : Hap → ℝ) : cellProb p (0, 0) = p (0, 0) ^ 2 := by
  simp [cellProb, geno, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

theorem prob_01 (p : Hap → ℝ) : cellProb p (0, 1) = 2 * p (0, 0) * p (0, 1) := by
  simp [cellProb, geno, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

theorem prob_02 (p : Hap → ℝ) : cellProb p (0, 2) = p (0, 1) ^ 2 := by
  simp [cellProb, geno, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

theorem prob_10 (p : Hap → ℝ) : cellProb p (1, 0) = 2 * p (0, 0) * p (1, 0) := by
  simp [cellProb, geno, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

theorem prob_11 (p : Hap → ℝ) : cellProb p (1, 1) = 2 * (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) := by
  simp [cellProb, geno, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

theorem prob_12 (p : Hap → ℝ) : cellProb p (1, 2) = 2 * p (0, 1) * p (1, 1) := by
  simp [cellProb, geno, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

theorem prob_20 (p : Hap → ℝ) : cellProb p (2, 0) = p (1, 0) ^ 2 := by
  simp [cellProb, geno, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

theorem prob_21 (p : Hap → ℝ) : cellProb p (2, 1) = 2 * p (1, 0) * p (1, 1) := by
  simp [cellProb, geno, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

theorem prob_22 (p : Hap → ℝ) : cellProb p (2, 2) = p (1, 1) ^ 2 := by
  simp [cellProb, geno, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

theorem sum_cells (f : Cell → ℝ) : ∑ g, f g = f (0, 0) + f (0, 1) + f (0, 2) + (f (1, 0) + f (1, 1) + f (1, 2)) + (f (2, 0) + f (2, 1) + f (2, 2)) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]

theorem sum_haps (f : Hap → ℝ) : ∑ h, f h = f (0, 0) + f (0, 1) + (f (1, 0) + f (1, 1)) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]

theorem prob_nonneg {p : Hap → ℝ} (hp : Simplex p) (g : Cell) : 0 ≤ cellProb p g :=
  sum_nonneg fun h _ => sum_nonneg fun k _ => ite_nonneg (mul_nonneg (hp.1 h) (hp.1 k)) le_rfl

theorem prob_sum {p : Hap → ℝ} (hp : Simplex p) : ∑ g, cellProb p g = 1 := by
  have hs := hp.2
  rw [sum_haps] at hs
  rw [sum_cells, prob_00, prob_01, prob_02, prob_10, prob_11, prob_12, prob_20, prob_21, prob_22]
  linear_combination (p (0, 0) + p (0, 1) + (p (1, 0) + p (1, 1)) + 1) * hs

/-! ## Existence -/

theorem exists_max (n : Cell → ℕ) : ∃ p, IsMaxLikelihood n p := by
  have hc : IsCompact {p : Hap → ℝ | Simplex p} := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ ?_
    · have h1 : IsClosed {p : Hap → ℝ | ∀ h, 0 ≤ p h} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun h => isClosed_le continuous_const (continuous_apply h)
      have h2 : IsClosed {p : Hap → ℝ | ∑ h, p h = 1} := isClosed_eq (continuous_finsetSum _ fun h _ => continuous_apply h) continuous_const
      exact h1.inter h2
    · intro p hp h _
      exact ⟨hp.1 h, hp.2 ▸ single_le_sum (fun k _ => hp.1 k) (mem_univ h)⟩
  have hne : {p : Hap → ℝ | Simplex p}.Nonempty := ⟨fun _ => 1 / 4, fun _ => by norm_num, by rw [sum_haps]; norm_num⟩
  have hcont : Continuous (likelihood n) := by
    unfold likelihood cellProb
    refine continuous_finsetProd _ fun g _ => Continuous.pow (continuous_finsetSum _ fun h _ => continuous_finsetSum _ fun k _ => ?_) _
    split_ifs <;> fun_prop
  obtain ⟨p, hp, hmax⟩ := hc.exists_isMaxOn hne hcont.continuousOn
  exact ⟨p, hp, fun q hq => hmax hq⟩

/-! ## Interior -/

theorem likelihood_pos {p : Hap → ℝ} (hp : InteriorSimplex p) (n : Cell → ℕ) : 0 < likelihood n p := prod_pos fun g _ => pow_pos (cell_mass_pos hp g) _

theorem max_pos {n : Cell → ℕ} {p : Hap → ℝ} (h : IsMaxLikelihood n p) : 0 < likelihood n p := by
  have hu : InteriorSimplex (fun _ => 1 / 4) := ⟨fun _ => by norm_num, by rw [sum_haps]; norm_num⟩
  exact (likelihood_pos hu n).trans_le (h.2 _ ⟨fun h => (hu.1 h).le, hu.2⟩)

theorem max_prob_pos {n : Cell → ℕ} {p : Hap → ℝ} (h : IsMaxLikelihood n p) {g : Cell} (hg : 1 ≤ n g) : 0 < cellProb p g := by
  refine lt_of_le_of_ne (prob_nonneg h.1 g) fun e => ?_
  have h0 := prod_ne_zero_iff.mp (max_pos h).ne' g (mem_univ g)
  rw [← e, zero_pow (Nat.one_le_iff_ne_zero.mp hg)] at h0
  exact h0 rfl

theorem max_interior {n : Cell → ℕ} {p : Hap → ℝ} (h : IsMaxLikelihood n p) (hn : ∀ g, 1 ≤ n g) : InteriorSimplex p := by
  refine ⟨fun k => lt_of_le_of_ne (h.1.1 k) fun e => ?_, h.1.2⟩
  obtain ⟨a, b⟩ := k
  fin_cases a <;> fin_cases b
  · change 0 = p (0, 0) at e
    have := max_prob_pos h (hn (0, 0))
    rw [prob_00, ← e] at this
    norm_num at this
  · change 0 = p (0, 1) at e
    have := max_prob_pos h (hn (0, 2))
    rw [prob_02, ← e] at this
    norm_num at this
  · change 0 = p (1, 0) at e
    have := max_prob_pos h (hn (2, 0))
    rw [prob_20, ← e] at this
    norm_num at this
  · change 0 = p (1, 1) at e
    have := max_prob_pos h (hn (2, 2))
    rw [prob_22, ← e] at this
    norm_num at this

/-! ## The logarithm of the likelihood -/

theorem log_likelihood {p : Hap → ℝ} (hp : InteriorSimplex p) (n : Cell → ℕ) : Real.log (likelihood n p) = ∑ g, n g * Real.log (cellProb p g) := by
  rw [likelihood, Real.log_prod fun g _ => (pow_pos (cell_mass_pos hp g) _).ne']
  exact sum_congr rfl fun g _ => Real.log_pow _ _

/-- A strict form of `log x ≤ x - 1`, summed: relative entropy is positive for different distributions. -/
theorem entropy_zero {p q : Hap → ℝ} (hp : InteriorSimplex p) (hq : InteriorSimplex q) (h : ∑ h, q h * (Real.log (q h) - Real.log (p h)) ≤ 0) : q = p := by
  have term (k : Hap) : q k - p k ≤ q k * (Real.log (q k) - Real.log (p k)) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hp.1 k) (hq.1 k))
    rw [Real.log_div (hp.1 k).ne' (hq.1 k).ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hq.1 k).le
    have h3 : q k * (p k / q k - 1) = p k - q k := by have := (hq.1 k).ne'; field_simp
    linarith
  have hzero : ∑ k, (q k * (Real.log (q k) - Real.log (p k)) - (q k - p k)) = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun k _ => sub_nonneg.mpr (term k))
    rw [sum_sub_distrib, sum_sub_distrib, hp.2, hq.2]
    linarith
  have each := (sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.mpr (term k)).mp hzero
  funext k
  by_contra hne
  have hx : p k / q k ≠ 1 := fun e => hne ((div_eq_one_iff_eq (hq.1 k).ne').mp e).symm
  have h1 := Real.log_lt_sub_one_of_pos (div_pos (hp.1 k) (hq.1 k)) hx
  rw [Real.log_div (hp.1 k).ne' (hq.1 k).ne'] at h1
  have h2 := mul_lt_mul_of_pos_left h1 (hq.1 k)
  have h3 : q k * (p k / q k - 1) = p k - q k := by have := (hq.1 k).ne'; field_simp
  have h4 := each k (mem_univ k)
  linarith

/-- Concavity of the logarithm at the two phases of a double heterozygote. -/
theorem log_mix {t a b : ℝ} (h0 : 0 < t) (h1 : t < 1) (ha : 0 < a) (hb : 0 < b) : t * Real.log a + (1 - t) * Real.log b ≤ Real.log (t * a + (1 - t) * b) := by
  have hm : 0 < t * a + (1 - t) * b := add_pos (mul_pos h0 ha) (mul_pos (sub_pos.mpr h1) hb)
  have ea := Real.log_le_sub_one_of_pos (div_pos ha hm)
  have eb := Real.log_le_sub_one_of_pos (div_pos hb hm)
  rw [Real.log_div ha.ne' hm.ne'] at ea
  rw [Real.log_div hb.ne' hm.ne'] at eb
  have h2 := mul_le_mul_of_nonneg_left ea h0.le
  have h3 := mul_le_mul_of_nonneg_left eb (sub_pos.mpr h1).le
  have h4 : t * (a / (t * a + (1 - t) * b) - 1) + (1 - t) * (b / (t * a + (1 - t) * b) - 1) = 0 := by field_simp; ring
  linarith

theorem theta_mem {p : Hap → ℝ} (hp : InteriorSimplex p) : 0 < theta p ∧ theta p < 1 := by
  have h1 := mul_pos (hp.1 (0, 0)) (hp.1 (1, 1))
  have h2 := mul_pos (hp.1 (0, 1)) (hp.1 (1, 0))
  exact ⟨div_pos h1 (add_pos h1 h2), (div_lt_one (add_pos h1 h2)).mpr (by linarith)⟩

theorem max_fixed {n : Cell → ℕ} {p : Hap → ℝ} (h : IsMaxLikelihood n p) (hn : ∀ g, 1 ≤ n g) :
    emStep (fun g => (n g : ℝ) / ∑ g', (n g' : ℝ)) (theta p) = p := by
  have hp := max_interior h hn
  obtain ⟨t0, t1⟩ := theta_mem hp
  have npos (g : Cell) : (0 : ℝ) < n g := by exact_mod_cast hn g
  have hM : (0 : ℝ) < ∑ g', (n g' : ℝ) := sum_pos (fun g _ => npos g) univ_nonempty
  generalize hMdef : ∑ g', (n g' : ℝ) = M at hM ⊢
  rw [sum_cells] at hMdef
  let q := emStep (fun g => (n g : ℝ) / M) (theta p)
  have q00 : q (0, 0) = (2 * n (0, 0) + n (0, 1) + n (1, 0) + n (1, 1) * theta p) / (2 * M) := by simp [q, emStep]; field_simp
  have q01 : q (0, 1) = (2 * n (0, 2) + n (0, 1) + n (1, 2) + n (1, 1) * (1 - theta p)) / (2 * M) := by simp [q, emStep]; field_simp
  have q10 : q (1, 0) = (2 * n (2, 0) + n (1, 0) + n (2, 1) + n (1, 1) * (1 - theta p)) / (2 * M) := by simp [q, emStep]; field_simp
  have q11 : q (1, 1) = (2 * n (2, 2) + n (1, 2) + n (2, 1) + n (1, 1) * theta p) / (2 * M) := by simp [q, emStep]; field_simp
  have t1' : 0 < 1 - theta p := sub_pos.mpr t1
  have hq : InteriorSimplex q := by
    constructor
    · rintro ⟨a, b⟩
      have := npos (0, 0); have := npos (0, 1); have := npos (0, 2); have := npos (1, 0); have := npos (1, 1)
      have := npos (1, 2); have := npos (2, 0); have := npos (2, 1); have := npos (2, 2)
      fin_cases a <;> fin_cases b
      · change 0 < q (0, 0); rw [q00]; positivity
      · change 0 < q (0, 1); rw [q01]; positivity
      · change 0 < q (1, 0); rw [q10]; positivity
      · change 0 < q (1, 1); rw [q11]; positivity
    · rw [sum_haps, q00, q01, q10, q11]
      field_simp
      linarith
  have hle := Real.log_le_log (likelihood_pos hq n) (h.2 q ⟨fun k => (hq.1 k).le, hq.2⟩)
  rw [log_likelihood hq, log_likelihood hp, sum_cells, sum_cells] at hle
  have a0 := hp.1 (0, 0); have a1 := hp.1 (0, 1); have a2 := hp.1 (1, 0); have a3 := hp.1 (1, 1)
  have b0 := hq.1 (0, 0); have b1 := hq.1 (0, 1); have b2 := hq.1 (1, 0); have b3 := hq.1 (1, 1)
  -- the double heterozygotes
  have hc := log_mix t0 t1 (div_pos (mul_pos b0 b3) (mul_pos a0 a3)) (div_pos (mul_pos b1 b2) (mul_pos a1 a2))
  have hmix : theta p * (q (0, 0) * q (1, 1) / (p (0, 0) * p (1, 1))) + (1 - theta p) * (q (0, 1) * q (1, 0) / (p (0, 1) * p (1, 0))) =
      cellProb q (1, 1) / cellProb p (1, 1) := by
    rw [prob_11, prob_11, theta]
    have := (add_pos (mul_pos a0 a3) (mul_pos a1 a2)).ne'
    field_simp
    ring
  rw [hmix, Real.log_div (cell_mass_pos hq _).ne' (cell_mass_pos hp _).ne', Real.log_div (mul_pos b0 b3).ne' (mul_pos a0 a3).ne',
    Real.log_div (mul_pos b1 b2).ne' (mul_pos a1 a2).ne', Real.log_mul b0.ne' b3.ne', Real.log_mul a0.ne' a3.ne', Real.log_mul b1.ne' b2.ne',
    Real.log_mul a1.ne' a2.ne'] at hc
  have hc' := mul_le_mul_of_nonneg_left hc (npos (1, 1)).le
  have lsq (x : ℝ) : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  have lpr {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (2 * x * y) = Real.log 2 + Real.log x + Real.log y := by
    rw [Real.log_mul (mul_pos two_pos hx).ne' hy.ne', Real.log_mul two_ne_zero hx.ne']
  rw [prob_00, prob_01, prob_02, prob_10, prob_12, prob_20, prob_21, prob_22, prob_00, prob_01, prob_02, prob_10, prob_12, prob_20, prob_21, prob_22, lsq, lsq, lsq, lsq, lsq,
    lsq, lsq, lsq, lpr b0 b1, lpr b0 b2, lpr b1 b3, lpr b2 b3, lpr a0 a1, lpr a0 a2, lpr a1 a3, lpr a2 a3] at hle
  refine entropy_zero hp hq ?_
  rw [sum_haps]
  have m0 : 2 * M * q (0, 0) = 2 * n (0, 0) + n (0, 1) + n (1, 0) + n (1, 1) * theta p := by rw [q00]; field_simp
  have m1 : 2 * M * q (0, 1) = 2 * n (0, 2) + n (0, 1) + n (1, 2) + n (1, 1) * (1 - theta p) := by rw [q01]; field_simp
  have m2 : 2 * M * q (1, 0) = 2 * n (2, 0) + n (1, 0) + n (2, 1) + n (1, 1) * (1 - theta p) := by rw [q10]; field_simp
  have m3 : 2 * M * q (1, 1) = 2 * n (2, 2) + n (1, 2) + n (2, 1) + n (1, 1) * theta p := by rw [q11]; field_simp
  have hscaled : 2 * M * (q (0, 0) * (Real.log (q (0, 0)) - Real.log (p (0, 0))) + q (0, 1) * (Real.log (q (0, 1)) - Real.log (p (0, 1))) +
      (q (1, 0) * (Real.log (q (1, 0)) - Real.log (p (1, 0))) + q (1, 1) * (Real.log (q (1, 1)) - Real.log (p (1, 1))))) ≤ 0 := by
    have expand : 2 * M * (q (0, 0) * (Real.log (q (0, 0)) - Real.log (p (0, 0))) + q (0, 1) * (Real.log (q (0, 1)) - Real.log (p (0, 1))) +
        (q (1, 0) * (Real.log (q (1, 0)) - Real.log (p (1, 0))) + q (1, 1) * (Real.log (q (1, 1)) - Real.log (p (1, 1))))) =
        (2 * M * q (0, 0)) * (Real.log (q (0, 0)) - Real.log (p (0, 0))) + (2 * M * q (0, 1)) * (Real.log (q (0, 1)) - Real.log (p (0, 1))) +
        ((2 * M * q (1, 0)) * (Real.log (q (1, 0)) - Real.log (p (1, 0))) + (2 * M * q (1, 1)) * (Real.log (q (1, 1)) - Real.log (p (1, 1)))) := by ring
    rw [expand, m0, m1, m2, m3]
    linarith
  exact nonpos_of_mul_nonpos_right hscaled (by positivity)

/-! ## Distance from the true frequencies -/

/-- The chi-square distance of observed cell frequencies `f` from the expected ones. -/
@[expose] def chiSq (p : Hap → ℝ) (f : Cell → ℝ) : ℝ := ∑ g, (f g - cellProb p g) ^ 2 / cellProb p g

theorem chiSq_nonneg {p : Hap → ℝ} (hp : InteriorSimplex p) (f : Cell → ℝ) : 0 ≤ chiSq p f :=
  sum_nonneg fun g _ => div_nonneg (sq_nonneg _) (cell_mass_pos hp g).le

theorem log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * (Real.sqrt x - 1) := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

/-- The Hellinger distance between the fitted and the observed cell frequencies is at most the chi-square distance of the observed from the true ones. -/
theorem hellinger {n : Cell → ℕ} {r p : Hap → ℝ} (h : IsMaxLikelihood n r) (hp : InteriorSimplex p) {M : ℝ} (hM : 0 < M) (hsum : ∑ g, (n g : ℝ) = M) :
    ∑ g, (Real.sqrt (cellProb r g) - Real.sqrt (n g / M)) ^ 2 ≤ chiSq p fun g => n g / M := by
  let f : Cell → ℝ := fun g => n g / M
  have hf0 (g : Cell) : 0 ≤ f g := div_nonneg (Nat.cast_nonneg _) hM.le
  have hf1 : ∑ g, f g = 1 := by rw [← sum_div, hsum, div_self hM.ne']
  have hr0 := prob_nonneg h.1
  have hlog : ∑ g, f g * Real.log (cellProb p g) ≤ ∑ g, f g * Real.log (cellProb r g) := by
    have h1 := Real.log_le_log (likelihood_pos hp n) (h.2 p ⟨fun k => (hp.1 k).le, hp.2⟩)
    have h2 : Real.log (likelihood n r) = ∑ g, n g * Real.log (cellProb r g) := by
      rw [likelihood, Real.log_prod fun g hg => prod_ne_zero_iff.mp (max_pos h).ne' g hg]
      exact sum_congr rfl fun g _ => Real.log_pow _ _
    rw [log_likelihood hp, h2] at h1
    have h3 := div_le_div_of_nonneg_right h1 hM.le
    rw [sum_div, sum_div] at h3
    simp_rw [mul_div_right_comm] at h3
    exact h3
  have term (g : Cell) : (Real.sqrt (cellProb r g) - Real.sqrt (f g)) ^ 2 ≤
      cellProb r g + f g - 2 * f g - f g * Real.log (cellProb r g) + f g * Real.log (cellProb p g) + (f g ^ 2 / cellProb p g - f g) := by
    have hP := cell_mass_pos hp g
    rw [sub_sq, Real.sq_sqrt (hr0 g), Real.sq_sqrt (hf0 g)]
    rcases (hf0 g).eq_or_lt with e | hpos
    · rw [← e]; simp
    · have hng : 1 ≤ n g := by
        by_contra hc
        have : n g = 0 := by omega
        simp [f, this] at hpos
      have hR := max_prob_pos h hng
      have e1 := log_le_sqrt (div_pos hR hpos)
      have e2 := Real.log_le_sub_one_of_pos (div_pos hpos hP)
      rw [Real.log_div hR.ne' hpos.ne', Real.sqrt_div (hr0 g)] at e1
      rw [Real.log_div hpos.ne' hP.ne'] at e2
      have hs := Real.sqrt_pos.mpr hpos
      have hss := Real.mul_self_sqrt (hf0 g)
      have e3 := mul_le_mul_of_nonneg_left e1 hpos.le
      have e4 := mul_le_mul_of_nonneg_left e2 hpos.le
      have e5 : f g * (2 * (Real.sqrt (cellProb r g) / Real.sqrt (f g) - 1)) = 2 * Real.sqrt (cellProb r g) * Real.sqrt (f g) - 2 * f g := by
        have : f g * (Real.sqrt (cellProb r g) / Real.sqrt (f g)) = Real.sqrt (cellProb r g) * Real.sqrt (f g) := by
          rw [mul_div_assoc', div_eq_iff hs.ne']
          linear_combination -(Real.sqrt (cellProb r g)) * hss
        linear_combination 2 * this
      have e6 : f g * (f g / cellProb p g - 1) = f g ^ 2 / cellProb p g - f g := by ring
      linarith
  have hchi : chiSq p f = ∑ g, f g ^ 2 / cellProb p g - 1 := by
    have e (g : Cell) : (f g - cellProb p g) ^ 2 / cellProb p g = f g ^ 2 / cellProb p g - 2 * f g + cellProb p g := by
      have := (cell_mass_pos hp g).ne'
      field_simp
      ring
    unfold chiSq
    simp_rw [e]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hf1, cell_mass_one hp]
    ring
  change _ ≤ chiSq p f
  refine (sum_le_sum fun g _ => term g).trans ?_
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [prob_sum h.1, hf1, hchi]
  linarith

/-- The squared distance of a maximizer from the true frequencies is at most four times the chi-square distance. -/
theorem max_distance {n : Cell → ℕ} {r p : Hap → ℝ} (h : IsMaxLikelihood n r) (hp : InteriorSimplex p) {M : ℝ} (hM : 0 < M) (hsum : ∑ g, (n g : ℝ) = M) :
    ∑ k, (r k - p k) ^ 2 ≤ 4 * chiSq p fun g => n g / M := by
  let f : Cell → ℝ := fun g => n g / M
  have hf0 (g : Cell) : 0 ≤ f g := div_nonneg (Nat.cast_nonneg _) hM.le
  have h1 := hellinger h hp hM hsum
  have corner (k : Hap) (g : Cell) (hr : cellProb r g = r k ^ 2) (hq : cellProb p g = p k ^ 2) :
      (r k - p k) ^ 2 ≤ 2 * (Real.sqrt (cellProb r g) - Real.sqrt (f g)) ^ 2 + 2 * ((f g - cellProb p g) ^ 2 / cellProb p g) := by
    have hk := hp.1 k
    rw [hr, Real.sqrt_sq (h.1.1 k), hq]
    have hs := Real.sqrt_nonneg (f g)
    have e : f g - p k ^ 2 = (Real.sqrt (f g) - p k) * (Real.sqrt (f g) + p k) := by linear_combination -(Real.sq_sqrt (hf0 g))
    have hb : (Real.sqrt (f g) - p k) ^ 2 ≤ (f g - p k ^ 2) ^ 2 / p k ^ 2 := by
      rw [e, le_div_iff₀ (by positivity), mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    nlinarith [sq_nonneg (r k - Real.sqrt (f g) - (Real.sqrt (f g) - p k))]
  have c0 := corner (0, 0) (0, 0) (prob_00 r) (prob_00 p)
  have c1 := corner (0, 1) (0, 2) (prob_02 r) (prob_02 p)
  have c2 := corner (1, 0) (2, 0) (prob_20 r) (prob_20 p)
  have c3 := corner (1, 1) (2, 2) (prob_22 r) (prob_22 p)
  have pick (F : Cell → ℝ) (hF : ∀ g, 0 ≤ F g) : F (0, 0) + F (0, 2) + F (2, 0) + F (2, 2) ≤ ∑ g, F g := by
    rw [sum_cells]
    have := hF (0, 1); have := hF (1, 0); have := hF (1, 1); have := hF (1, 2); have := hF (2, 1)
    linarith
  have p1 := pick (fun g => (Real.sqrt (cellProb r g) - Real.sqrt (f g)) ^ 2) fun g => sq_nonneg _
  have p2 := pick (fun g => (f g - cellProb p g) ^ 2 / cellProb p g) fun g => div_nonneg (sq_nonneg _) (cell_mass_pos hp g).le
  change _ ≤ chiSq p f at h1
  change _ ≤ chiSq p f at p2
  change _ ≤ 4 * chiSq p f
  rw [sum_haps]
  linarith

/-- The map to the phase probability is Lipschitz at an interior point. -/
theorem theta_lipschitz {r p : Hap → ℝ} (hr : Simplex r) (hp : InteriorSimplex p) :
    (theta r - theta p) ^ 2 ≤ 4 * (∑ k, (r k - p k) ^ 2) / (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) ^ 2 := by
  have a0 := hp.1 (0, 0); have a1 := hp.1 (0, 1); have a2 := hp.1 (1, 0); have a3 := hp.1 (1, 1)
  have b0 := hr.1 (0, 0); have b1 := hr.1 (0, 1); have b2 := hr.1 (1, 0); have b3 := hr.1 (1, 1)
  have sp := hp.2
  have sr := hr.2
  rw [sum_haps] at sp sr
  have hZ : 0 < p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0) := by positivity
  have key : |theta r - theta p| * (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) ≤ |r (0, 0) * r (1, 1) - p (0, 0) * p (1, 1)| + |r (0, 1) * r (1, 0) - p (0, 1) * p (1, 0)| := by
    generalize hA : p (0, 0) * p (1, 1) = A at *
    generalize hB : p (0, 1) * p (1, 0) = B at *
    have hA0 : 0 < A := hA ▸ mul_pos a0 a3
    have hB0 : 0 < B := hB ▸ mul_pos a1 a2
    have hA' : 0 ≤ r (0, 0) * r (1, 1) := mul_nonneg b0 b3
    have hB' : 0 ≤ r (0, 1) * r (1, 0) := mul_nonneg b1 b2
    rw [theta, theta, hA, hB]
    generalize r (0, 0) * r (1, 1) = A' at *
    generalize r (0, 1) * r (1, 0) = B' at *
    rw [← abs_of_pos hZ, ← abs_mul, abs_of_pos hZ]
    rcases (add_nonneg hA' hB').eq_or_lt with e | hpos
    · have eA : A' = 0 := by linarith
      rw [eA]
      have : (0 / (0 + B') - A / (A + B)) * (A + B) = -A := by field_simp; ring
      rw [this, abs_neg, zero_sub, abs_neg]
      linarith [abs_nonneg (B' - B)]
    · have e : (A' / (A' + B') - A / (A + B)) * (A + B) = (B' / (A' + B')) * (A' - A) - (A' / (A' + B')) * (B' - B) := by field_simp; ring
      rw [e]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hpos).mpr (by linarith))
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hpos).mpr (by linarith))
  have prod (x y x' y' : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hx : 0 ≤ x') (hx1 : x' ≤ 1) : |x * y - x' * y'| ≤ |x - x'| + |y - y'| := by
    rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hy]
      exact mul_le_of_le_one_right (abs_nonneg _) hy1
    · rw [abs_mul, abs_of_nonneg hx]
      exact mul_le_of_le_one_left (abs_nonneg _) hx1
  have k1 := prod (r (0, 0)) (r (1, 1)) (p (0, 0)) (p (1, 1)) b3 (by linarith) a0.le (by linarith)
  have k2 := prod (r (0, 1)) (r (1, 0)) (p (0, 1)) (p (1, 0)) b2 (by linarith) a1.le (by linarith)
  rw [le_div_iff₀ (by positivity), sum_haps, ← sq_abs (theta r - theta p), ← mul_pow, ← sq_abs (r (0, 0) - p (0, 0)), ← sq_abs (r (0, 1) - p (0, 1)),
    ← sq_abs (r (1, 0) - p (1, 0)), ← sq_abs (r (1, 1) - p (1, 1))]
  have hle := key.trans (add_le_add k1 k2)
  have hnn := mul_nonneg (abs_nonneg (theta r - theta p)) hZ.le
  refine (pow_le_pow_left₀ hnn hle 2).trans ?_
  nlinarith [sq_nonneg (|r (0, 0) - p (0, 0)| - |r (0, 1) - p (0, 1)|), sq_nonneg (|r (0, 0) - p (0, 0)| - |r (1, 0) - p (1, 0)|),
    sq_nonneg (|r (0, 0) - p (0, 0)| - |r (1, 1) - p (1, 1)|), sq_nonneg (|r (0, 1) - p (0, 1)| - |r (1, 0) - p (1, 0)|),
    sq_nonneg (|r (0, 1) - p (0, 1)| - |r (1, 1) - p (1, 1)|), sq_nonneg (|r (1, 0) - p (1, 0)| - |r (1, 1) - p (1, 1)|)]

end Likelihood

theorem thm5A_max_likelihood_proof :
    (∀ n : Cell → ℕ, ∃ p, IsMaxLikelihood n p) ∧
      ∀ (n : Cell → ℕ) (p : Hap → ℝ), (∀ g, 1 ≤ n g) → IsMaxLikelihood n p → InteriorSimplex p ∧ emStep (fun g => (n g : ℝ) / ∑ g', (n g' : ℝ)) (theta p) = p :=
  ⟨Likelihood.exists_max, fun _ _ hn h => ⟨Likelihood.max_interior h hn, Likelihood.max_fixed h hn⟩⟩

end PhantomEpistasis
