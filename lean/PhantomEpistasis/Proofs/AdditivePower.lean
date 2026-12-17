-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs.Cone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Power of the fifth contrast and the symmetric slice

We evaluate the five cell probabilities entering the contrast and cancel the
corner frequencies before taking the sharp bound on the closed simplex.
For the quadratic cone's slice formula, we locate the maximum by factoring
the difference of the two power values at a root of the cubic.
-/

public noncomputable section

namespace PhantomEpistasis

namespace SWHelpers

lemma sum_hap (f : Hap → ℝ) :
    ∑ h, f h = (f (0, 0) + f (0, 1)) + (f (1, 0) + f (1, 1)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

/-- The central cell has two unordered pairs. Each corner has one ordered pair. -/
lemma five_cells (p : Hap → ℝ) :
    cellProb p (1, 1) = 2 * (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) ∧
    cellProb p (0, 0) = p (0, 0) ^ 2 ∧ cellProb p (0, 2) = p (0, 1) ^ 2 ∧
    cellProb p (2, 0) = p (1, 0) ^ 2 ∧ cellProb p (2, 2) = p (1, 1) ^ 2 := by
  simp only [cellProb, sum_hap]
  simp (config := { decide := true })
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Each pair of corner terms loses its two inverse squared frequencies. -/
lemma corner_pair (a d t : ℝ) (ha : 0 < a) (hd : 0 < d) (ht : 0 < t) :
    (a * d / t) ^ 2 / 4 * (1 / a ^ 2 + 1 / d ^ 2) = (a ^ 2 + d ^ 2) / (4 * t ^ 2) := by
  field_simp
  ring

lemma cancel_corner_weights (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    let t := a * d + b * c
    (1 - 2 * (a * d / t)) ^ 2 /
        (1 / (2 * t) + (a * d / t) ^ 2 / 4 * (1 / a ^ 2 + 1 / d ^ 2) +
          (1 - a * d / t) ^ 2 / 4 * (1 / b ^ 2 + 1 / c ^ 2)) =
      4 * (a * d - b * c) ^ 2 / ((a + d) ^ 2 + (b + c) ^ 2) := by
  intro t
  have ht : 0 < t := by unfold t; positivity
  have hθ : 1 - a * d / t = b * c / t := by
    field_simp
    unfold t
    ring
  have hv : 1 / (2 * t) + (a ^ 2 + d ^ 2) / (4 * t ^ 2) +
      (b ^ 2 + c ^ 2) / (4 * t ^ 2) = ((a + d) ^ 2 + (b + c) ^ 2) / (4 * t ^ 2) := by
    field_simp
    unfold t
    ring
  rw [hθ, corner_pair a d t ha hd ht, corner_pair b c t hb hc ht, hv]
  field_simp
  unfold t
  ring

end SWHelpers

open SWHelpers

theorem thm5B_SW5_proof (p : Hap → ℝ) (hp : InteriorSimplex p) :
    SW5 p = 4 * LD p ^ 2 / ((p (0, 0) + p (1, 1)) ^ 2 + (p (0, 1) + p (1, 0)) ^ 2) := by
  obtain ⟨h11, h00, h02, h20, h22⟩ := five_cells p
  rw [SW5, VphenoN, h11, h00, h22, h02, h20]
  exact cancel_corner_weights _ _ _ _ (hp.1 (0, 0)) (hp.1 (0, 1)) (hp.1 (1, 0)) (hp.1 (1, 1))

namespace SWHelpers

/-- When the first product dominates, four times the determinant is bounded by
the mass of the first pair. Equality in the power bound forces all mass onto it. -/
lemma dominant_pair (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + d + (b + c) = 1) (hdom : b * c ≤ a * d) :
    4 * (a * d - b * c) ^ 2 / ((a + d) ^ 2 + (b + c) ^ 2) ≤ 1 / 4 ∧
    (4 * (a * d - b * c) ^ 2 / ((a + d) ^ 2 + (b + c) ^ 2) = 1 / 4 →
      a = 1 / 2 ∧ b = 0 ∧ c = 0 ∧ d = 1 / 2) := by
  have hpos : 0 < (a + d) ^ 2 + (b + c) ^ 2 := by
    nlinarith only [sq_nonneg (a + d - (b + c)), congrArg (fun x : ℝ => x ^ 2) hs]
  have hdet : 0 ≤ 4 * (a * d - b * c) := by linarith
  have hpair : 4 * (a * d - b * c) ≤ (a + d) ^ 2 := by
    nlinarith only [sq_nonneg (a - d), mul_nonneg hb hc]
  have hm : (a + d) ^ 2 ≤ a + d := by
    nlinarith only [mul_nonneg (add_nonneg ha hd) (show 0 ≤ 1 - (a + d) by linarith)]
  have hsq := pow_le_pow_left₀ hdet (hpair.trans hm) 2
  constructor
  · rw [div_le_iff₀ hpos]
    nlinarith only [hsq, sq_nonneg (b + c)]
  · intro heq
    rw [div_eq_iff hpos.ne'] at heq
    have hz : b + c = 0 := by nlinarith only [heq, hsq]
    have hfull : a + d = 1 := by linarith
    have hone : 4 * (a * d - b * c) = 1 := by
      rw [hz, hfull] at heq
      nlinarith only [hdet, heq]
    have he : a = d := by
      nlinarith only [hone, mul_nonneg hb hc, congrArg (fun x : ℝ => x ^ 2) hfull]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma as_vector (p : Hap → ℝ) :
    p = hapVec (p (0, 0)) (p (0, 1)) (p (1, 0)) (p (1, 1)) := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

end SWHelpers

theorem thm5B_SW5_bound_proof (p : Hap → ℝ) (hp : Simplex p) :
    4 * LD p ^ 2 / ((p (0, 0) + p (1, 1)) ^ 2 + (p (0, 1) + p (1, 0)) ^ 2) ≤ 1 / 4 ∧
      (4 * LD p ^ 2 / ((p (0, 0) + p (1, 1)) ^ 2 + (p (0, 1) + p (1, 0)) ^ 2) = 1 / 4 ↔
        p = hapVec (1 / 2) 0 0 (1 / 2) ∨ p = hapVec 0 (1 / 2) (1 / 2) 0) := by
  have hs := hp.2
  rw [sum_hap] at hs
  have ha := hp.1 (0, 0)
  have hb := hp.1 (0, 1)
  have hc := hp.1 (1, 0)
  have hd := hp.1 (1, 1)
  unfold LD
  rw [iff_iff_implies_and_implies, ← and_assoc]
  refine ⟨?_, by rintro (rfl | rfl) <;> norm_num [hapVec]⟩
  rcases le_total (p (0, 1) * p (1, 0)) (p (0, 0) * p (1, 1)) with h | h
  · obtain ⟨hbound, heq⟩ := dominant_pair _ _ _ _ ha hb hc hd (by linarith) h
    refine ⟨hbound, fun he => Or.inl ?_⟩
    obtain ⟨ea, eb, ec, ed⟩ := heq he
    exact (as_vector p).trans (by rw [ea, eb, ec, ed])
  · rw [← neg_sub, neg_sq, add_comm ((p (0, 0) + p (1, 1)) ^ 2)]
    obtain ⟨hbound, heq⟩ := dominant_pair _ _ _ _ hb ha hd hc (by linarith) h
    refine ⟨hbound, fun he => Or.inr ?_⟩
    obtain ⟨eb, ea, ed, ec⟩ := heq he
    exact (as_vector p).trans (by rw [ea, eb, ec, ed])

theorem thm5B_SW5_slice_proof (r : ℝ) (hr0 : -1 < r) (hr1 : r < 1) :
    InteriorSimplex (symP r) ∧ freq1 (symP r) = 1 / 2 ∧ freq2 (symP r) = 1 / 2 ∧
      LD (symP r) ^ 2 /
          (freq1 (symP r) * (1 - freq1 (symP r)) * freq2 (symP r) * (1 - freq2 (symP r))) = r ^ 2 ∧
      SW5 (symP r) = r ^ 2 / (2 * (1 + r ^ 2)) ∧
      StrictMonoOn (fun t : ℝ => t / (2 * (1 + t))) (Set.Icc 0 1) ∧
      (fun t : ℝ => t / (2 * (1 + t))) 1 = 1 / 4 := by
  have hp : InteriorSimplex (symP r) := by
    constructor
    · intro h
      unfold symP
      split <;> linarith
    · rw [sum_hap]
      norm_num [symP]
      ring
  have hf : freq1 (symP r) = 1 / 2 := by norm_num [freq1, symP]; ring
  have hg : freq2 (symP r) = 1 / 2 := by norm_num [freq2, symP]; ring
  have hD : LD (symP r) = r / 4 := by norm_num [LD, symP]; ring
  refine ⟨hp, hf, hg, ?_, ?_, ?_, by norm_num⟩
  · rw [hf, hg, hD]
    ring
  · rw [thm5B_SW5_proof _ hp, hD]
    have hs : (symP r (0, 0) + symP r (1, 1)) ^ 2 +
        (symP r (0, 1) + symP r (1, 0)) ^ 2 = (1 + r ^ 2) / 2 := by
      norm_num [symP]
      ring
    rw [hs]
    field_simp
    ring
  · intro a ha b hb hab
    have h₁ : 0 ≤ a := ha.1
    have h₂ : 0 ≤ b := hb.1
    exact (div_lt_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)

namespace SWHelpers

/-- The cubic changes sign on a rational interval narrow enough to bound the power. -/
lemma root_interval :
    ∃ s ∈ Set.Icc (0.36349087 : ℝ) 0.36349088, 5 * s ^ 3 + 3 * s ^ 2 + s - 1 = 0 := by
  have hc : Continuous (fun s : ℝ => 5 * s ^ 3 + 3 * s ^ 2 + s - 1) := by fun_prop
  exact intermediate_value_Icc (show (0.36349087 : ℝ) ≤ 0.36349088 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ _ from ⟨by norm_num, by norm_num⟩)

/-- At a root of the cubic the cross-multiplied difference has a double zero.
The remaining factor is positive throughout the open unit interval. -/
lemma strict_peak (s : ℝ) (hs : 0 < s) (hs' : s < 1 / 2)
    (hc : 5 * s ^ 3 + 3 * s ^ 2 + s - 1 = 0) (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hne : r ≠ s) :
    r ^ 2 * (1 - r) ^ 2 / (4 * (5 * r ^ 2 + 2 * r + 1)) <
      s ^ 2 * (1 - s) ^ 2 / (4 * (5 * s ^ 2 + 2 * s + 1)) := by
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  have hgap :
      s ^ 2 * (1 - s) ^ 2 * (4 * (5 * r ^ 2 + 2 * r + 1)) -
        r ^ 2 * (1 - r) ^ 2 * (4 * (5 * s ^ 2 + 2 * s + 1)) =
      4 * (r - s) ^ 2 * ((1 - s) ^ 2 + (5 * s ^ 2 + 2 * s + 1) * r * (2 - 2 * s - r)) +
        8 * (1 - s) * r * (r - s) * (5 * s ^ 3 + 3 * s ^ 2 + s - 1) := by ring
  rw [hgap, hc, mul_zero, add_zero]
  have hdiff := sub_ne_zero.mpr hne
  have hfactor : 0 < 2 - 2 * s - r := by linarith
  positivity

/-- Enclose each positive factor by its endpoint bounds, reversing the
denominator bounds for the quotient. -/
lemma power_interval (s : ℝ) (hl : 0.36349087 ≤ s) (hu : s ≤ 0.36349088) :
    0.00560495 < s ^ 2 * (1 - s) ^ 2 / (4 * (5 * s ^ 2 + 2 * s + 1)) ∧
    s ^ 2 * (1 - s) ^ 2 / (4 * (5 * s ^ 2 + 2 * s + 1)) < 0.00560505 := by
  have hs : 0 < s := by linarith
  have ht : 0 < 1 - s := by linarith
  constructor
  · calc
      (0.00560495 : ℝ) < 0.36349087 ^ 2 * (1 - 0.36349088) ^ 2 /
          (4 * (5 * 0.36349088 ^ 2 + 2 * 0.36349088 + 1)) := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (0.36349088 : ℝ) ^ 2 * (1 - 0.36349087) ^ 2 /
          (4 * (5 * 0.36349087 ^ 2 + 2 * 0.36349087 + 1)) := by gcongr
      _ < 0.00560505 := by norm_num

end SWHelpers

theorem thm5B_Squad_slice_peak_proof :
    (fun r : ℝ => r ^ 2 * (1 - r) ^ 2 / (4 * (5 * r ^ 2 + 2 * r + 1))) 0 = 0 ∧
      (fun r : ℝ => r ^ 2 * (1 - r) ^ 2 / (4 * (5 * r ^ 2 + 2 * r + 1))) 1 = 0 ∧
      ∃! rs : ℝ, 0 < rs ∧ rs < 1 ∧ 5 * rs ^ 3 + 3 * rs ^ 2 + rs - 1 = 0 ∧
        (∀ r, 0 < r → r < 1 → r ≠ rs →
          r ^ 2 * (1 - r) ^ 2 / (4 * (5 * r ^ 2 + 2 * r + 1)) <
            rs ^ 2 * (1 - rs) ^ 2 / (4 * (5 * rs ^ 2 + 2 * rs + 1))) ∧
        0.36349085 < rs ∧ rs < 0.36349095 ∧ 0.13212555 < rs ^ 2 ∧ rs ^ 2 < 0.13212565 ∧
        0.00560495 < rs ^ 2 * (1 - rs) ^ 2 / (4 * (5 * rs ^ 2 + 2 * rs + 1)) ∧
        rs ^ 2 * (1 - rs) ^ 2 / (4 * (5 * rs ^ 2 + 2 * rs + 1)) < 0.00560505 ∧
        2.7875 < (1 / 64) / (rs ^ 2 * (1 - rs) ^ 2 / (4 * (5 * rs ^ 2 + 2 * rs + 1))) ∧
        (1 / 64) / (rs ^ 2 * (1 - rs) ^ 2 / (4 * (5 * rs ^ 2 + 2 * rs + 1))) < 2.7885 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  obtain ⟨s, ⟨hl, hu⟩, hc⟩ := root_interval
  have hs : 0 < s := by linarith
  have hs' : s < 1 := by linarith
  have hmax := strict_peak s hs (by linarith) hc
  obtain ⟨hlo, hhi⟩ := power_interval s hl hu
  have hpos : 0 < s ^ 2 * (1 - s) ^ 2 / (4 * (5 * s ^ 2 + 2 * s + 1)) :=
    lt_trans (by norm_num) hlo
  refine ⟨s, ⟨hs, hs', hc, hmax, by linarith, by linarith, ?_, ?_, hlo, hhi, ?_, ?_⟩, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 2)
  · exact lt_of_le_of_lt (pow_le_pow_left₀ hs.le hu 2) (by norm_num)
  · rw [lt_div_iff₀ hpos]
    linarith only [hhi]
  · rw [div_lt_iff₀ hpos]
    linarith only [hlo]
  · rintro r ⟨hr, hr', _, hmax', _⟩
    by_contra hne
    exact (hmax r hr hr' hne).not_ge (hmax' s hs hs' (Ne.symm hne)).le

theorem thm5B_variance_channel_proof :
    cellProb (symP 0) (1, 1) = 1 / 4 ∧ cellProb (symP 0) (0, 0) = 1 / 16 ∧
      cellProb (symP 0) (0, 2) = 1 / 16 ∧ cellProb (symP 0) (2, 0) = 1 / 16 ∧
      cellProb (symP 0) (2, 2) = 1 / 16 ∧
      2 / cellProb (symP 0) (1, 1) + 4 * (1 / 2 / 2) ^ 2 * (2 / cellProb (symP 0) (0, 0)) = 16 ∧
      2 / (1 / 4 : ℝ) + 2 / (3 / 4) = 32 / 3 ∧
      ∀ N I σ : ℝ, σ ≠ 0 →
        N * ((1 / 2 * (1 - 1 / 2) * I ^ 2 / 4) / σ ^ 2) ^ 2 / 16 = N * (I / σ) ^ 4 / 4096 ∧
        N * ((1 / 2 * (1 - 1 / 2) * I ^ 2 / 4) / σ ^ 2) ^ 2 / (32 / 3) =
          3 * N * (I / σ) ^ 4 / 8192 := by
  obtain ⟨h11, h00, h02, h20, h22⟩ := five_cells (symP 0)
  rw [h11, h00, h02, h20, h22]
  norm_num [symP]
  intro N I σ hσ
  constructor <;> field_simp <;> ring

end PhantomEpistasis
