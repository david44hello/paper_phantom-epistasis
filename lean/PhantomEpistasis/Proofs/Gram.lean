-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs.Cone
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The dominance cone and its Gram matrices

The points in order are the haplotypes 00, 01, 10, 11. We take displacements from
the first point, so the three columns of a Gram factor recover all six lengths.
-/

public noncomputable section

namespace PhantomEpistasis

open Finset Matrix
open scoped MatrixOrder

private def edgeSq {K : ℕ} (x y : Fin K → ℝ) : ℝ := ∑ k, (x k - y k) ^ 2

private theorem edgeSq_nonneg {K : ℕ} (x y : Fin K → ℝ) : 0 ≤ edgeSq x y :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem edgeSq_comm {K : ℕ} (x y : Fin K → ℝ) : edgeSq x y = edgeSq y x :=
  sum_congr rfl fun _ _ => (sub_sq_comm _ _)

private def displacements {K : ℕ} (a b c e : Fin K → ℝ) : Matrix (Fin K) (Fin 3) ℝ :=
  of fun k => ![b k - a k, c k - a k, e k - a k]

private theorem gram_factor {K : ℕ} (a b c e : Fin K → ℝ) :
    gramMat (edgeSq a b) (edgeSq a c) (edgeSq b e) (edgeSq c e) (edgeSq a e) (edgeSq b c) =
      (displacements a b c e)ᴴ * displacements a b c e := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramMat, displacements, Matrix.mul_apply, edgeSq, Finset.mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib] <;>
    apply sum_congr rfl <;> intro k _ <;> ring

private theorem gram_inj {u v x y s t u' v' x' y' s' t' : ℝ}
    (h : gramMat u v x y s t = gramMat u' v' x' y' s' t') :
    u = u' ∧ v = v' ∧ x = x' ∧ y = y' ∧ s = s' ∧ t = t' := by
  have entry (i j : Fin 3) := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) h
  have h00 := entry 0 0
  have h11 := entry 1 1
  have h22 := entry 2 2
  have h01 := entry 0 1
  have h02 := entry 0 2
  have h12 := entry 1 2
  norm_num [gramMat] at h00 h11 h22 h01 h02 h12
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem points_of_gram {u v x y s t : ℝ} (hG : (gramMat u v x y s t).PosSemidef) :
    ∃ a b c e : Fin 3 → ℝ, u = edgeSq a b ∧ v = edgeSq a c ∧ x = edgeSq b e ∧
      y = edgeSq c e ∧ s = edgeSq a e ∧ t = edgeSq b c := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
  let b := fun k => B k 0
  let c := fun k => B k 1
  let e := fun k => B k 2
  have hd : displacements 0 b c e = B := by
    ext k j
    fin_cases j <;> simp [displacements, b, c, e]
  refine ⟨0, b, c, e, gram_inj ?_⟩
  rw [gram_factor, hd]
  exact hB

private theorem edgeSq_triangle {K : ℕ} (x y z : Fin K → ℝ) :
    edgeSq x z ≤ (Real.sqrt (edgeSq x y) + Real.sqrt (edgeSq y z)) ^ 2 := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun k => x k - y k) (fun k => y k - z k)
  have he : edgeSq x z = edgeSq x y + edgeSq y z +
      2 * ∑ k, (x k - y k) * (y k - z k) := by
    simp only [edgeSq, Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [he, add_sq, Real.sq_sqrt (edgeSq_nonneg _ _), Real.sq_sqrt (edgeSq_nonneg _ _)]
  unfold edgeSq
  linarith only [h]

private theorem edgeSq_euler {K : ℕ} (a b c e : Fin K → ℝ) :
    edgeSq a e + edgeSq b c ≤ edgeSq a b + edgeSq a c + edgeSq b e + edgeSq c e := by
  simp only [edgeSq, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  linarith only [sq_nonneg (a k + e k - b k - c k)]

private theorem domW_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {K : ℕ}
    (q : Fin K → Hap → ℝ) (d : Fin K → ℝ) (hd : ∀ k, 0 ≤ d k) (i : Fin 5) :
    0 ≤ domW θ q d i := by
  have side (h h' : Hap) : 0 ≤ 2 * ∑ k, d k * (q k h - q k h') ^ 2 :=
    mul_nonneg zero_le_two (sum_nonneg fun k _ => mul_nonneg (hd k) (sq_nonneg _))
  fin_cases i
  · exact side (0, 0) (0, 1)
  · exact side (0, 0) (1, 0)
  · exact side (0, 1) (1, 1)
  · exact side (1, 0) (1, 1)
  · simp [domW]
    exact sum_nonneg fun k _ => mul_nonneg (hd k) (add_nonneg
      (mul_nonneg hθ0 (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hθ1) (sq_nonneg _)))

theorem thm4_uniform_sign_proof (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : Fin 5 → ℝ) :
    (w ∈ KquadPlus θ → ∀ i, 0 ≤ w i) ∧ (-w ∈ KquadPlus θ → ∀ i, w i ≤ 0) := by
  have pos (v : Fin 5 → ℝ) (hv : v ∈ KquadPlus θ) : ∀ i, 0 ≤ v i := by
    obtain ⟨_, q, d, _, hd, rfl⟩ := hv
    exact domW_nonneg hθ0 hθ1 q d hd
  refine ⟨pos w, fun h i => ?_⟩
  simpa using pos (-w) h i

private theorem domW_neg (θ : ℝ) {K : ℕ} (q : Fin K → Hap → ℝ) (d : Fin K → ℝ) :
    domW θ q (-d) = -domW θ q d := by
  funext i
  fin_cases i <;> simp [domW, sum_neg_distrib]

/-- All five coordinates are determined by the six squared distances. -/
private theorem domW_distances (θ : ℝ) {K : ℕ} (q : Fin K → Hap → ℝ) (d : Fin K → ℝ)
    (f : Hap → Fin K → ℝ)
    (hf : ∀ h h', 2 * ∑ k, d k * (q k h - q k h') ^ 2 = edgeSq (f h) (f h')) :
    domW θ q d 0 = edgeSq (f (0, 0)) (f (0, 1)) ∧
    domW θ q d 1 = edgeSq (f (0, 0)) (f (1, 0)) ∧
    domW θ q d 2 = edgeSq (f (0, 1)) (f (1, 1)) ∧
    domW θ q d 3 = edgeSq (f (1, 0)) (f (1, 1)) ∧
    2 * domW θ q d 4 =
      θ * edgeSq (f (0, 0)) (f (1, 1)) + (1 - θ) * edgeSq (f (0, 1)) (f (1, 0)) := by
  refine ⟨hf (0, 0) (0, 1), hf (0, 0) (1, 0), hf (0, 1) (1, 1), hf (1, 0) (1, 1), ?_⟩
  rw [← hf, ← hf]
  simp [domW, Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem thm4_gram_implies_proof (e1sq e2sq e3sq e4sq l1sq l2sq : ℝ) (he1 : 0 ≤ e1sq) (he2 : 0 ≤ e2sq)
    (he3 : 0 ≤ e3sq) (he4 : 0 ≤ e4sq) (hl1 : 0 ≤ l1sq) (hl2 : 0 ≤ l2sq)
    (hG : (gramMat e1sq e2sq e3sq e4sq l1sq l2sq).PosSemidef) :
    l1sq ≤ (min (Real.sqrt e1sq + Real.sqrt e3sq) (Real.sqrt e2sq + Real.sqrt e4sq)) ^ 2 ∧
      l2sq ≤ (min (Real.sqrt e1sq + Real.sqrt e2sq) (Real.sqrt e3sq + Real.sqrt e4sq)) ^ 2 ∧
      l1sq + l2sq ≤ e1sq + e2sq + e3sq + e4sq := by
  obtain ⟨a, b, c, e, rfl, rfl, rfl, rfl, rfl, rfl⟩ := points_of_gram hG
  refine ⟨?_, ?_, edgeSq_euler a b c e⟩
  · rw [min_def]
    split
    · exact edgeSq_triangle a b e
    · exact edgeSq_triangle a c e
  · rw [min_def]
    split
    · rw [edgeSq_comm a b]
      exact edgeSq_triangle b a c
    · rw [edgeSq_comm c e]
      exact edgeSq_triangle b e c

/-- Scaling each coordinate by the square root of twice its weight embeds the four
haplotypes into a space with one dimension per variant. -/
private theorem gram_of_domW {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : Fin 5 → ℝ)
    {K : ℕ} (q : Fin K → Hap → ℝ) (d : Fin K → ℝ)
    (hq : ∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) (hd : ∀ k, 0 ≤ d k)
    (hw : w = domW θ q d ∨ -w = domW θ q d) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ |2 * w 4| = θ * s + (1 - θ) * t ∧
      (gramMat |w 0| |w 1| |w 2| |w 3| s t).PosSemidef ∧
      (gramMat |w 0| |w 1| |w 2| |w 3| s t).rank ≤ K ∧
      s + t ≤ |w 0| + |w 1| + |w 2| + |w 3| := by
  have ha (i : Fin 5) : |w i| = domW θ q d i := by
    have hsign := thm4_uniform_sign_proof θ hθ0 hθ1 w
    rcases hw with h | h
    · rw [abs_of_nonneg (hsign.1 ⟨K, q, d, hq, hd, h⟩ i), h]
    · rw [abs_of_nonpos (hsign.2 ⟨K, q, d, hq, hd, h⟩ i), ← h, Pi.neg_apply]
  let f (h : Hap) (k : Fin K) := Real.sqrt (2 * d k) * q k h
  have hf (h h' : Hap) :
      2 * ∑ k, d k * (q k h - q k h') ^ 2 = edgeSq (f h) (f h') := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    dsimp [f]
    rw [← mul_sub, mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (hd k)), mul_assoc]
  obtain ⟨h0, h1, h2, h3, h4⟩ := domW_distances θ q d f hf
  refine ⟨edgeSq (f (0, 0)) (f (1, 1)), edgeSq (f (0, 1)) (f (1, 0)),
    edgeSq_nonneg _ _, edgeSq_nonneg _ _, ?_⟩
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp only [ha, h0, h1, h2, h3, h4, gram_factor, true_and]
  exact ⟨posSemidef_conjTranspose_mul_self _,
    (rank_mul_le_left _ _).trans (rank_le_width _), edgeSq_euler _ _ _ _⟩

theorem thm4_gram_proof (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : Fin 5 → ℝ) (hw : w ∈ Kquad θ) :
    ∃ l1sq l2sq : ℝ, 0 ≤ l1sq ∧ 0 ≤ l2sq ∧ |2 * w 4| = θ * l1sq + (1 - θ) * l2sq ∧
      (gramMat |w 0| |w 1| |w 2| |w 3| l1sq l2sq).PosSemidef ∧
      l1sq + l2sq ≤ |w 0| + |w 1| + |w 2| + |w 3| := by
  obtain ⟨K, q, d, hq, hd, hw'⟩ : ∃ (K : ℕ) (q : Fin K → Hap → ℝ) (d : Fin K → ℝ),
      (∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) ∧ (∀ k, 0 ≤ d k) ∧ (w = domW θ q d ∨ -w = domW θ q d) := by
    rcases hw with ⟨K, q, d, hq, hd, h⟩ | ⟨K, q, d, hq, hd, h⟩
    · exact ⟨K, q, d, hq, hd, .inl h⟩
    · exact ⟨K, q, d, hq, hd, .inr h⟩
  obtain ⟨s, t, hs, ht, h5, hG, _, he⟩ := gram_of_domW hθ0 hθ1 w q d hq hd hw'
  exact ⟨s, t, hs, ht, h5, hG, he⟩

theorem thm4_gram_single_proof (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (q : Fin 1 → Hap → ℝ)
    (d : Fin 1 → ℝ) (hq : ∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) :
    ∃ l1sq l2sq : ℝ, 0 ≤ l1sq ∧ 0 ≤ l2sq ∧ |2 * domW θ q d 4| = θ * l1sq + (1 - θ) * l2sq ∧
      (gramMat |domW θ q d 0| |domW θ q d 1| |domW θ q d 2| |domW θ q d 3| l1sq l2sq).PosSemidef ∧
      (gramMat |domW θ q d 0| |domW θ q d 1| |domW θ q d 2| |domW θ q d 3| l1sq l2sq).rank ≤ 1 := by
  obtain ⟨d', hd', hw⟩ : ∃ d' : Fin 1 → ℝ, (∀ k, 0 ≤ d' k) ∧
      (domW θ q d = domW θ q d' ∨ -domW θ q d = domW θ q d') := by
    rcases le_total 0 (d 0) with h | h
    · exact ⟨d, fun k => by fin_cases k; exact h, .inl rfl⟩
    · exact ⟨-d, fun k => by fin_cases k; exact neg_nonneg.mpr h, .inr (domW_neg θ q d).symm⟩
  obtain ⟨s, t, hs, ht, h5, hG, hr, _⟩ := gram_of_domW hθ0 hθ1 _ q d' hq hd' hw
  exact ⟨s, t, hs, ht, h5, hG, hr⟩

theorem thm4_quadrilateral_proof (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : Fin 5 → ℝ)
    (hw : w ∈ Kquad θ) :
    |2 * w 4| ≤ θ * (min (Real.sqrt |w 0| + Real.sqrt |w 2|) (Real.sqrt |w 1| + Real.sqrt |w 3|)) ^ 2 +
      (1 - θ) * (min (Real.sqrt |w 0| + Real.sqrt |w 1|) (Real.sqrt |w 2| + Real.sqrt |w 3|)) ^ 2 := by
  obtain ⟨s, t, hs, ht, h5, hG, _⟩ := thm4_gram_proof θ hθ0 hθ1 w hw
  obtain ⟨h₁, h₂, _⟩ := thm4_gram_implies_proof _ _ _ _ s t
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hs ht hG
  rw [h5]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hθ0)
    (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hθ1))

/-- Translate and rescale each coordinate into the unit interval. The extra unit
in the bound keeps the scale positive even for a constant coordinate. -/
private theorem frequencies_of_points {K : ℕ} (f : Hap → Fin K → ℝ) :
    ∃ (q : Fin K → Hap → ℝ) (d : Fin K → ℝ), (∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) ∧
      (∀ k, 0 ≤ d k) ∧
      ∀ h h', 2 * ∑ k, d k * (q k h - q k h') ^ 2 = edgeSq (f h) (f h') := by
  let B (k : Fin K) := 1 + ∑ h, |f h k|
  have hB (k : Fin K) : 0 < B k := by
    unfold B
    positivity
  refine ⟨fun k h => (f h k + B k) / (2 * B k), fun k => (2 * B k) ^ 2 / 2,
    ?_, fun k => by positivity, ?_⟩
  · intro k h
    have bound : |f h k| ≤ B k := by
      have hs : |f h k| ≤ ∑ h', |f h' k| :=
        single_le_sum (f := fun h' => |f h' k|) (fun _ _ => abs_nonneg _) (mem_univ h)
      unfold B
      linarith
    obtain ⟨lo, hi⟩ := abs_le.mp bound
    have hp : 0 < 2 * B k := mul_pos zero_lt_two (hB k)
    exact ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith)⟩
  · intro h h'
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    have hk := hB k
    field_simp
    ring

theorem thm4_gram_converse_proof (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : Fin 5 → ℝ)
    (hsign : (∀ i, 0 ≤ w i) ∨ (∀ i, w i ≤ 0)) (l1sq l2sq : ℝ) (hl1 : 0 ≤ l1sq) (hl2 : 0 ≤ l2sq)
    (h5 : |2 * w 4| = θ * l1sq + (1 - θ) * l2sq)
    (hG : (gramMat |w 0| |w 1| |w 2| |w 3| l1sq l2sq).PosSemidef) :
    ∃ (q : Fin 3 → Hap → ℝ) (d : Fin 3 → ℝ), (∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) ∧
      ((∀ k, 0 ≤ d k) ∨ (∀ k, d k ≤ 0)) ∧ w = domW θ q d := by
  obtain ⟨a, b, c, e, ha, hb, hc, he, hs, ht⟩ := points_of_gram hG
  let f (h : Hap) (k : Fin 3) := hapVec (a k) (b k) (c k) (e k) h
  obtain ⟨q, d, hq, hd, hf⟩ := frequencies_of_points f
  obtain ⟨h0, h1, h2, h3, h4⟩ := domW_distances θ q d f hf
  have hdiag : |2 * w 4| = |2 * domW θ q d 4| := by
    have hn := add_nonneg (mul_nonneg hθ0 hl1) (mul_nonneg (sub_nonneg.mpr hθ1) hl2)
    rw [h5, ← abs_of_nonneg hn, hs, ht, h4]
    rfl
  have habs (i : Fin 5) : |w i| = domW θ q d i := by
    fin_cases i
    · exact ha.trans h0.symm
    · exact hb.trans h1.symm
    · exact hc.trans h2.symm
    · exact he.trans h3.symm
    · rw [abs_mul, abs_mul, abs_of_nonneg (domW_nonneg hθ0 hθ1 q d hd 4)] at hdiag
      exact mul_left_cancel₀ (by norm_num : |(2 : ℝ)| ≠ 0) hdiag
  rcases hsign with h | h
  · refine ⟨q, d, hq, .inl hd, ?_⟩
    funext i
    exact (abs_of_nonneg (h i)).symm.trans (habs i)
  · refine ⟨q, -d, hq, .inr (fun k => neg_nonpos.mpr (hd k)), ?_⟩
    rw [domW_neg]
    funext i
    rw [Pi.neg_apply, ← habs, abs_of_nonpos (h i), neg_neg]

theorem thm4_pure_outside_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (μ0 α1 α2 βAA : ℝ)
    (hD : LD p ≠ 0) (hβ : βAA ≠ 0) :
    |2 * W5 (theta p) (saturated μ0 α1 α2 0 0 βAA 0 0 0)| = 2 * |βAA| * |1 - 2 * theta p| ∧
      0 < 2 * |βAA| * |1 - 2 * theta p| ∧
      Wvec (theta p) (saturated μ0 α1 α2 0 0 βAA 0 0 0) ∉ Kquad (theta p) := by
  have ha := mul_pos (hp.1 (0, 0)) (hp.1 (1, 1))
  have hb := mul_pos (hp.1 (0, 1)) (hp.1 (1, 0))
  have hsum := add_pos ha hb
  have hθ0 : 0 ≤ theta p := (div_pos ha hsum).le
  have hθ1 : theta p ≤ 1 := (div_le_one hsum).mpr (le_add_of_nonneg_right hb.le)
  have hne : 1 - 2 * theta p ≠ 0 := by
    intro h
    unfold theta at h
    field_simp at h
    apply hD
    unfold LD
    linarith only [h]
  let μ := saturated μ0 α1 α2 0 0 βAA 0 0 0
  have h5 : W5 (theta p) μ = βAA * (1 - 2 * theta p) := by
    norm_num [W5, μ, saturated]
    ring
  have heq : |2 * W5 (theta p) μ| = 2 * |βAA| * |1 - 2 * theta p| := by
    rw [h5, ← mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpos := mul_pos (mul_pos zero_lt_two (abs_pos.mpr hβ)) (abs_pos.mpr hne)
  refine ⟨heq, hpos, fun hw => ?_⟩
  have h := thm4_quadrilateral_proof (theta p) hθ0 hθ1 (Wvec (theta p) μ) hw
  have h1 : W1 μ = 0 := by norm_num [W1, μ, saturated]; ring
  have h2 : W2 μ = 0 := by norm_num [W2, μ, saturated]; ring
  have h3 : W3 μ = 0 := by norm_num [W3, μ, saturated]; ring
  have h4 : W4 μ = 0 := by norm_num [W4, μ, saturated]; ring
  simp [Wvec, h1, h2, h3, h4, heq] at h
  exact hpos.not_ge h

end PhantomEpistasis
