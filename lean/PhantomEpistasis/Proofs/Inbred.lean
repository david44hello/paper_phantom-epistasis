-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Details
public import PhantomEpistasis.Proofs.Thm2
public import PhantomEpistasis.Proofs.SecondMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Inbreeding: the diplotype law, heterozygosity at a homozygote corner, and first-order bounds in `F` -/

public noncomputable section

namespace PhantomEpistasis

open Finset Thm2

theorem thm2B_inbred_law_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (F : ℝ) (hF0 : ∀ h, -p h / (1 - p h) ≤ F) (hF1 : F < 1) :
    (∀ h h', 0 ≤ (1 - F) * (p h * p h') + if h = h' then F * p h else 0) ∧
      ∑ h, ∑ h', ((1 - F) * (p h * p h') + if h = h' then F * p h else 0) = 1 := by
  constructor
  · intro h h'
    split_ifs with e
    · subst e
      have := (thm2B_em_fixed_point_proof p hp F hF0 hF1).1 h
      nlinarith
    · have := mul_pos (sub_pos.mpr hF1) (mul_pos (hp.1 h) (hp.1 h'))
      linarith
  · have inner (h : Hap) : ∑ h', ((1 - F) * (p h * p h') + if h = h' then F * p h else 0) = p h := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2]
      simp
      ring
    simp_rw [inner]
    exact hp.2

/-- The conditional probability of identity by descent at a homozygote corner lies between `0` and `F/p_h`. -/
theorem ibd_bounds {p : Hap → ℝ} (hp : InteriorSimplex p) {F : ℝ} (hF0 : 0 ≤ F) (hF1 : F < 1) (h : Hap) :
    0 < (1 - F) * p h + F ∧ 0 ≤ F / ((1 - F) * p h + F) ∧ F / ((1 - F) * p h + F) ≤ F * (1 / p h) := by
  have hh := hp.1 h
  have hle : p h ≤ 1 := by
    rw [← hp.2]
    exact single_le_sum (fun k _ => (hp.1 k).le) (mem_univ h)
  have hge : p h ≤ (1 - F) * p h + F := by nlinarith
  have hpos := hh.trans_le hge
  refine ⟨hpos, div_nonneg hF0 hpos.le, ?_⟩
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hh hge) hF0

/-- At the homozygote corner `h` the mean of any function of the two states is a mixture of the independent pair, with weight `1 - f_h`, and of the
identical pair, with weight `f_h`. -/
theorem inbred_corner {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {p : Hap → ℝ} (hp : InteriorSimplex p) (law : ChromLaw Ω p) {F : ℝ} (hF0 : 0 ≤ F) (hF1 : F < 1)
    (f : Hap → Ω → Hap → Ω → ℝ) (h : Hap) :
    inbredCellMean F law.ν f (geno h h) = (1 - F / ((1 - F) * p h + F)) * ((∑ ω, ∑ ω', law.ν h ω * law.ν h ω' * f h ω h ω') / (p h * p h)) +
      F / ((1 - F) * p h + F) * ((∑ ω, law.ν h ω * f h ω h ω) / p h) := by
  have hh := (hp.1 h).ne'
  have hd := (ibd_bounds hp hF0 hF1 h).1.ne'
  rw [inbredCellMean, corner_numI, corner_denI, inner_prob, law.marg]
  have hd' : (1 - F) * (p h * p h) + F * p h ≠ 0 := by
    rw [show (1 - F) * (p h * p h) + F * p h = p h * ((1 - F) * p h + F) by ring]
    exact mul_ne_zero hh hd
  field_simp
  ring

/-- The mean of a dominance model at the homozygote corner of an outbred population. -/
theorem dom_pair_moment {p : Hap → ℝ} (hp : InteriorSimplex p) {K : ℕ} (law : ChromLaw (Fin K → Fin 2) p) (m : ℝ) (a d : Fin K → ℝ) (h : Hap) :
    (∑ ω, ∑ ω', law.ν h ω * law.ν h ω' * domValue m a d h ω h ω') / (p h * p h) = domDiplotypeMean m a d (fun k t => condFreq law.ν p k t) h h := by
  rw [← condExp_domValue_diplotype hp law m a d h h, condExp, sum4_ite, probEv, sum4_ite]
  simp [ite_and, inner_prob]

/-- An allele's mean over one chromosome with haplotype `h` is its conditional frequency. -/
theorem allele_mean {p : Hap → ℝ} (hp : InteriorSimplex p) {K : ℕ} (law : ChromLaw (Fin K → Fin 2) p) (h : Hap) (k : Fin K) :
    (∑ ω, law.ν h ω * ((ω k).val : ℝ)) = p h * condFreq law.ν p k h := by
  rw [condFreq, mul_div_cancel₀ _ (hp.1 h).ne']
  refine sum_congr rfl fun ω _ => ?_
  generalize ω k = b
  fin_cases b <;> simp

/-- With two identical chromosomes no locus is heterozygous. -/
theorem dom_ibd_moment {p : Hap → ℝ} (hp : InteriorSimplex p) {K : ℕ} (law : ChromLaw (Fin K → Fin 2) p) (m : ℝ) (a d : Fin K → ℝ) (h : Hap) :
    (∑ ω, law.ν h ω * domValue m a d h ω h ω) / p h = m + ∑ k, 2 * a k * condFreq law.ν p k h := by
  have e (ω : Fin K → Fin 2) : law.ν h ω * domValue m a d h ω h ω = law.ν h ω * m + ∑ k, 2 * a k * (law.ν h ω * ((ω k).val : ℝ)) := by
    rw [domValue, mul_add, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [ite_eq_right (by omega)]
    ring
  simp_rw [e]
  rw [sum_add_distrib, ← sum_mul, law.marg, sum_comm]
  simp_rw [← mul_sum, allele_mean hp law]
  rw [add_div, mul_div_cancel_left₀ _ (hp.1 h).ne', sum_div]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, mul_div_cancel_left₀ _ (hp.1 h).ne']

theorem thm2B_inbred_heterozygosity_proof (p : Hap → ℝ) (hp : InteriorSimplex p) {K : ℕ} (law : ChromLaw (Fin K → Fin 2) p) (F : ℝ) (hF0 : 0 ≤ F)
    (hF1 : F < 1) (h : Hap) (k : Fin K) :
    inbredCellMean F law.ν (fun _ ω _ ω' => if (ω k).val + (ω' k).val = 1 then 1 else 0) (geno h h) =
      (1 - F / ((1 - F) * p h + F)) * (2 * condFreq law.ν p k h * (1 - condFreq law.ν p k h)) := by
  have hf : (fun (_ : Hap) (ω : Fin K → Fin 2) (_ : Hap) (ω' : Fin K → Fin 2) => if (ω k).val + (ω' k).val = 1 then (1 : ℝ) else 0) =
      domValue 0 0 (Pi.single k 1) := by
    funext _ ω _ ω'
    rw [domValue, sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [hf, inbred_corner hp law hF0 hF1, dom_pair_moment hp law, dom_ibd_moment hp law, domDiplotypeMean]
  rw [sum_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp only [Pi.zero_apply, Pi.single_eq_same, mul_zero, zero_mul, sum_const_zero, add_zero, zero_add, one_mul]
  ring

/-- Inbreeding does not change the mean of a heterozygous genotype cell. -/
theorem inbred_heterozygous {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ν : Hap → Ω → ℝ) {F : ℝ} (hF1 : F < 1) (f : Hap → Ω → Hap → Ω → ℝ) (g : Cell)
    (hg : g.1 = 1 ∨ g.2 = 1) : inbredCellMean F ν f g = cellMean ν f g := by
  rw [inbredCellMean, hetero_num F ν f g hg, hetero_den F ν g hg, mul_div_mul_left _ _ (sub_pos.mpr hF1).ne']
  rfl

theorem thm2B_inbred_domW_proof (p : Hap → ℝ) (hp : InteriorSimplex p) {K : ℕ} (law : ChromLaw (Fin K → Fin 2) p) (μ0 : ℝ) (a d : Fin K → ℝ) (F : ℝ)
    (hF0 : 0 ≤ F) (hF1 : F < 1) (i : Fin 5) :
    |Wvec (theta p) (inbredCellMean F law.ν (domValue μ0 a d)) i - domW (theta p) (fun k h => condFreq law.ν p k h) d i| ≤
      F * (∑ k, |d k|) * ∑ h, 1 / p h := by
  obtain ⟨t0, t1, _⟩ := Efficiency.theta_bounds hp
  let q := fun k h => condFreq law.ν p k h
  let H : Hap → ℝ := fun h => ∑ k, d k * (2 * q k h * (1 - q k h))
  let s : Hap → ℝ := fun h => F / ((1 - F) * p h + F) * H h
  have hH (h : Hap) : |H h| ≤ (∑ k, |d k|) / 2 := by
    rw [sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    obtain ⟨q0, q1⟩ := condFreq_mem hp law k h
    have hb : 0 ≤ 2 * q k h * (1 - q k h) := mul_nonneg (mul_nonneg zero_le_two q0) (sub_nonneg.mpr q1)
    rw [abs_mul, abs_of_nonneg hb, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    nlinarith [sq_nonneg (2 * q k h - 1)]
  have hs (h : Hap) : |s h| ≤ F * (∑ k, |d k|) * (1 / p h) / 2 := by
    obtain ⟨_, f0, f1⟩ := ibd_bounds hp hF0 hF1 h
    rw [abs_mul, abs_of_nonneg f0]
    calc _ ≤ F * (1 / p h) * ((∑ k, |d k|) / 2) := mul_le_mul f1 (hH h) (abs_nonneg _) (f0.trans f1)
      _ = _ := by ring
  have corner (h : Hap) : inbredCellMean F law.ν (domValue μ0 a d) (geno h h) = cellMean law.ν (domValue μ0 a d) (geno h h) - s h := by
    have hout : cellMean law.ν (domValue μ0 a d) (geno h h) = domDiplotypeMean μ0 a d q h h := by
      obtain ⟨c0, c1, c2, c3, _⟩ := cellMean_domValue hp law μ0 a d
      obtain ⟨h1, h2⟩ := h
      fin_cases h1 <;> fin_cases h2
      exacts [c0, c1, c2, c3]
    rw [hout, inbred_corner hp law hF0 hF1, dom_pair_moment hp law, dom_ibd_moment hp law]
    have hdiff : domDiplotypeMean μ0 a d q h h - (μ0 + ∑ k, 2 * a k * q k h) = H h := by
      simp only [domDiplotypeMean, H]
      rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      ring
    simp only [s]
    rw [← hdiff]
    ring
  have c00 := corner (0, 0)
  have c02 := corner (0, 1)
  have c20 := corner (1, 0)
  have c22 := corner (1, 1)
  have hz (g : Cell) (hg : g.1 = 1 ∨ g.2 = 1) := inbred_heterozygous law.ν hF1 (domValue μ0 a d) g hg
  have e01 := hz (0, 1) (Or.inr rfl)
  have e10 := hz (1, 0) (Or.inl rfl)
  have e12 := hz (1, 2) (Or.inl rfl)
  have e21 := hz (2, 1) (Or.inr rfl)
  have e11 := hz (1, 1) (Or.inl rfl)
  have g00 : geno (0, 0) (0, 0) = (0, 0) := by decide
  have g02 : geno (0, 1) (0, 1) = (0, 2) := by decide
  have g20 : geno (1, 0) (1, 0) = (2, 0) := by decide
  have g22 : geno (1, 1) (1, 1) = (2, 2) := by decide
  rw [g00] at c00
  rw [g02] at c02
  rw [g20] at c20
  rw [g22] at c22
  rw [← thm4_W_dom_proof p hp law μ0 a d]
  have s00 := abs_le.mp (hs (0, 0))
  have s01 := abs_le.mp (hs (0, 1))
  have s10 := abs_le.mp (hs (1, 0))
  have s11 := abs_le.mp (hs (1, 1))
  have hC : 0 ≤ F * ∑ k, |d k| := mul_nonneg hF0 (sum_nonneg fun k _ => abs_nonneg _)
  have n00 := mul_nonneg hC (one_div_pos.mpr (hp.1 (0, 0))).le
  have n01 := mul_nonneg hC (one_div_pos.mpr (hp.1 (0, 1))).le
  have n10 := mul_nonneg hC (one_div_pos.mpr (hp.1 (1, 0))).le
  have n11 := mul_nonneg hC (one_div_pos.mpr (hp.1 (1, 1))).le
  have htot : F * (∑ k, |d k|) * ∑ h, 1 / p h = F * (∑ k, |d k|) * (1 / p (0, 0)) + F * (∑ k, |d k|) * (1 / p (0, 1)) + F * (∑ k, |d k|) * (1 / p (1, 0)) +
      F * (∑ k, |d k|) * (1 / p (1, 1)) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  rw [htot]
  generalize F * (∑ k, |d k|) * (1 / p (0, 0)) = b00 at *
  generalize F * (∑ k, |d k|) * (1 / p (0, 1)) = b01 at *
  generalize F * (∑ k, |d k|) * (1 / p (1, 0)) = b10 at *
  generalize F * (∑ k, |d k|) * (1 / p (1, 1)) = b11 at *
  have t1' : 0 ≤ 1 - theta p := by linarith
  have w1 := mul_le_mul_of_nonneg_left (add_le_add s00.2 s11.2) t0.le
  have w2 := mul_le_mul_of_nonneg_left (add_le_add s00.1 s11.1) t0.le
  have w3 := mul_le_mul_of_nonneg_left (add_le_add s01.2 s10.2) t1'
  have w4 := mul_le_mul_of_nonneg_left (add_le_add s01.1 s10.1) t1'
  have w5 := mul_le_mul_of_nonneg_right t1.le (add_nonneg n00 n11)
  have w6 := mul_le_mul_of_nonneg_right (show 1 - theta p ≤ 1 by linarith) (add_nonneg n01 n10)
  have k1 : |W1 (inbredCellMean F law.ν (domValue μ0 a d)) - W1 (cellMean law.ν (domValue μ0 a d))| ≤ b00 + b01 + b10 + b11 := by
    rw [W1, W1, c00, c02, e01, abs_le]
    constructor <;> linarith
  have k2 : |W2 (inbredCellMean F law.ν (domValue μ0 a d)) - W2 (cellMean law.ν (domValue μ0 a d))| ≤ b00 + b01 + b10 + b11 := by
    rw [W2, W2, c00, c20, e10, abs_le]
    constructor <;> linarith
  have k3 : |W3 (inbredCellMean F law.ν (domValue μ0 a d)) - W3 (cellMean law.ν (domValue μ0 a d))| ≤ b00 + b01 + b10 + b11 := by
    rw [W3, W3, c02, c22, e12, abs_le]
    constructor <;> linarith
  have k4 : |W4 (inbredCellMean F law.ν (domValue μ0 a d)) - W4 (cellMean law.ν (domValue μ0 a d))| ≤ b00 + b01 + b10 + b11 := by
    rw [W4, W4, c20, c22, e21, abs_le]
    constructor <;> linarith
  have k5 : |W5 (theta p) (inbredCellMean F law.ν (domValue μ0 a d)) - W5 (theta p) (cellMean law.ν (domValue μ0 a d))| ≤ b00 + b01 + b10 + b11 := by
    rw [W5, W5, c00, c02, c20, c22, e11, abs_le]
    constructor <;> linarith
  fin_cases i
  exacts [k1, k2, k3, k4, k5]

theorem thm2B_inbred_dVar_proof (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (law : ChromLaw Ω p) (μ0 : ℝ)
    (x : Hap → Ω → ℝ) (σε2 F : ℝ) (hF0 : 0 ≤ F) (hF1 : F < 1) (v : Hap → ℝ)
    (hv : ∀ h, v h = (∑ ω, law.ν h ω * x h ω ^ 2) / p h - ((∑ ω, law.ν h ω * x h ω) / p h) ^ 2) :
    |dVar (theta p) (inbredCellVar F law.ν (addValue μ0 x) σε2) - theta p * (1 - theta p) * IAA (cellMean law.ν (addValue μ0 x)) ^ 2 / 4| ≤
      F * ∑ h, v h / p h := by
  obtain ⟨t0, t1, _⟩ := Efficiency.theta_bounds hp
  have hv0 (h : Hap) : 0 ≤ v h := by
    have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun ω => law.ν h ω * x h ω) (f := fun ω => law.ν h ω) (g := fun ω => law.ν h ω * x h ω ^ 2)
      (fun ω _ => law.nonneg h ω) (fun ω _ => mul_nonneg (law.nonneg h ω) (sq_nonneg _)) (fun ω _ => le_of_eq (by ring))
    rw [law.marg] at hcs
    have hh := hp.1 h
    rw [hv, div_pow, sub_nonneg, div_le_div_iff₀ (by positivity) hh]
    nlinarith
  have corner (G : ℝ) (hG0 : 0 ≤ G) (hG1 : G < 1) (h : Hap) := thm2B_inbred_corner_variance_proof p hp law μ0 x σε2 G hG0 hG1 h (v h) (hv h)
  have zero (g : Cell) : inbredCellVar 0 law.ν (addValue μ0 x) σε2 g = cellVar law.ν (addValue μ0 x) σε2 g := by
    simp [inbredCellVar, inbredCellMean, inbredWeight, cellVar, cellMean, condExp, probEv]
  have center : inbredCellVar F law.ν (addValue μ0 x) σε2 (1, 1) = cellVar law.ν (addValue μ0 x) σε2 (1, 1) := by
    have h1 := inbred_heterozygous law.ν hF1 (fun h ω h' ω' => addValue μ0 x h ω h' ω' ^ 2 + σε2) (1, 1) (Or.inl rfl)
    have h2 := inbred_heterozygous law.ν hF1 (addValue μ0 x) (1, 1) (Or.inl rfl)
    unfold inbredCellVar cellVar
    rw [h2]
    congr 1
  have g00 : geno (0, 0) (0, 0) = (0, 0) := by decide
  have g02 : geno (0, 1) (0, 1) = (0, 2) := by decide
  have g20 : geno (1, 0) (1, 0) = (2, 0) := by decide
  have g22 : geno (1, 1) (1, 1) = (2, 2) := by decide
  have shift (h : Hap) : inbredCellVar F law.ν (addValue μ0 x) σε2 (geno h h) = cellVar law.ν (addValue μ0 x) σε2 (geno h h) +
      2 * (F / ((1 - F) * p h + F) * v h) := by
    rw [← zero, corner F hF0 hF1 h, corner 0 le_rfl zero_lt_one h]
    simp
    ring
  have s00 := shift (0, 0)
  have s02 := shift (0, 1)
  have s20 := shift (1, 0)
  have s22 := shift (1, 1)
  rw [g00] at s00
  rw [g02] at s02
  rw [g20] at s20
  rw [g22] at s22
  have base := (thm3_variance_identity_proof p hp law μ0 x σε2 _ _ rfl rfl).1
  have hf (h : Hap) : 0 ≤ F / ((1 - F) * p h + F) * v h ∧ F / ((1 - F) * p h + F) * v h ≤ F * (v h / p h) := by
    obtain ⟨_, f0, f1⟩ := ibd_bounds hp hF0 hF1 h
    refine ⟨mul_nonneg f0 (hv0 h), (mul_le_mul_of_nonneg_right f1 (hv0 h)).trans_eq ?_⟩
    ring
  have b00 := hf (0, 0)
  have b01 := hf (0, 1)
  have b10 := hf (1, 0)
  have b11 := hf (1, 1)
  have htot : F * ∑ h, v h / p h = F * (v (0, 0) / p (0, 0)) + F * (v (0, 1) / p (0, 1)) + F * (v (1, 0) / p (1, 0)) + F * (v (1, 1) / p (1, 1)) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  rw [← base, htot]
  simp only [dVar, center, s00, s02, s20, s22]
  generalize F / ((1 - F) * p (0, 0) + F) * v (0, 0) = u00 at *
  generalize F / ((1 - F) * p (0, 1) + F) * v (0, 1) = u01 at *
  generalize F / ((1 - F) * p (1, 0) + F) * v (1, 0) = u10 at *
  generalize F / ((1 - F) * p (1, 1) + F) * v (1, 1) = u11 at *
  have t1' : 0 ≤ 1 - theta p := by linarith
  have w1 := mul_nonneg t0.le (add_nonneg b00.1 b11.1)
  have w2 := mul_nonneg t1' (add_nonneg b01.1 b10.1)
  have w3 := mul_le_mul_of_nonneg_right t1.le (add_nonneg b00.1 b11.1)
  have w4 := mul_le_mul_of_nonneg_right (show 1 - theta p ≤ 1 by linarith) (add_nonneg b01.1 b10.1)
  rw [abs_le]
  constructor <;> nlinarith

end PhantomEpistasis
