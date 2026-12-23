-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

public noncomputable section

namespace PhantomEpistasis
open Finset Matrix

/-! # Equality conditions for the sharp limit

Two deformations of the checkerboard suffice. Moving its common level tests the total
edge mass. Moving the midpoint in the single-coordinate configuration tests how this
mass splits between opposite edges. Both tests are polynomial up to a maximum and a
minimum, so the bounds, unlike the inverse covariance, extend to every face.
-/

namespace SharpLimit

private def cost (P Q u z : ℝ) : ℝ :=
  (1-P-Q)*u^2 + P*(u-(1/2-z)^2)^2 + Q*(u-(1/2+z)^2)^2

private def cap (r P Q : ℝ) : ℝ :=
  min ((1-r)^2/64) (min (cost P Q ((P+Q)/4) 0) (cost P Q (1/8) ((P-Q)/8)))

private theorem masses {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : (a+d)+(b+c) = 1) :
    0 ≤ a*d ∧ a*d ≤ 1 ∧ 0 ≤ 2*(a+d)*b ∧ 0 ≤ 2*(a+d)*c ∧
      2*(a+d)*b + 2*(a+d)*c ≤ 1 := by
  refine ⟨by positivity, ?_, by positivity, by positivity, ?_⟩
  · exact (mul_le_of_le_one_right ha (by linarith : d ≤ 1)).trans (by linarith)
  · nlinarith only [sq_nonneg (a+d-(b+c)), congrArg (fun r => r^2) hs]

private theorem cost_cap {r P Q s S : ℝ} (hr : 0 ≤ r) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (ht : P+Q ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1-r)
    (h : ∀ u z : ℝ, -1/2 ≤ z → z ≤ 1/2 → S ≤ s^2 * cost P Q u z) :
    S ≤ cap r P Q := by
  have drop (u z : ℝ) (lo : -1/2 ≤ z) (hi : z ≤ 1/2) : S ≤ cost P Q u z := by
    have hnn : 0 ≤ 1-P-Q := by linarith
    have hn : 0 ≤ cost P Q u z := by unfold cost; positivity
    exact (h u z lo hi).trans (mul_le_of_le_one_left hn (by nlinarith))
  apply le_min
  · have hc := h (1/8) 0 (by norm_num) (by norm_num)
    have ht' : cost P Q (1/8) 0 = 1/64 := by unfold cost; ring
    rw [ht'] at hc
    nlinarith only [hc, pow_le_pow_left₀ hs hs' 2]
  · exact le_min (drop _ _ (by norm_num) (by norm_num)) (drop _ _ (by linarith) (by linarith))

private theorem equal_case {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : (a+d)+(b+c) = 1) (h : 1/64 ≤ cap (a*d) (2*(a+d)*b) (2*(a+d)*c)) :
    (a = 1/2 ∧ d = 0 ∨ a = 0 ∧ d = 1/2) ∧ b = 1/4 ∧ c = 1/4 := by
  obtain ⟨hr,hr',_,_,ht⟩ := masses ha hb hc hd hs
  have had : a*d = 0 := by
    have hh := le_trans h (min_le_left _ _)
    nlinarith only [hr, hh, mul_nonneg hr (sub_nonneg.mpr hr')]
  let P := 2*(a+d)*b
  let Q := 2*(a+d)*c
  have hsum : P+Q = 1/2 := by
    have hlow : 1/64 ≤ cost P Q ((P+Q)/4) 0 := (h.trans (min_le_right _ _)).trans
      (min_le_left _ _)
    unfold cost at hlow
    nlinarith only [hlow, sq_nonneg (P+Q-1/2)]
  have hpq : P = Q := by
    let z := (P-Q)/8
    have hhigh : 1/64 ≤ cost P Q (1/8) z := (h.trans (min_le_right _ _)).trans
      (min_le_right _ _)
    have hx : cost P Q (1/8) z =
        1/64 - 11/8*z^2 - 31/2*z^4 := by
      have hp : P = 1/4+4*z := by unfold z; linarith
      have hq : Q = 1/4-4*z := by unfold z; linarith
      unfold cost
      rw [hp, hq]
      ring
    have hz : z = 0 := by nlinarith only [hhigh, hx, sq_nonneg z, sq_nonneg (z^2)]
    unfold z at hz
    linarith
  have hab : a+d = 1/2 := by
    unfold P Q at hsum
    nlinarith only [hs, hsum, congrArg (fun r => r^2) hs, sq_nonneg (a+d-(b+c))]
  unfold P Q at hpq
  rw [hab] at hpq
  refine ⟨?_, by linarith, by linarith⟩
  rcases mul_eq_zero.mp had with hh|hh
  · exact Or.inr ⟨hh, by linarith⟩
  · exact Or.inl ⟨by linarith, hh⟩

/-- The four entries at distance one from the centre of the grid carry the
squared lengths of the corresponding edges. -/
private def grid (s u A B C D : ℝ) (g : Cell) : ℝ :=
  s * !![u, u-A, u; u-B, u, u-C; u, u-D, u] g.1 g.2

private theorem grid_contrast (s u A B C D t : ℝ) :
    Wvec t (grid s u A B C D) = ![-2*s*A,-2*s*B,-2*s*C,-2*s*D,0] := by
  funext i
  fin_cases i <;> simp [Wvec, W1, W2, W3, W4, W5, grid] <;> ring

private theorem grid_cost (p : Hap → ℝ) (s u A B C D : ℝ)
    (hs : (p (0,0) + p (1,1)) + (p (0,1) + p (1,0)) = 1) :
    ∑ g, cellProb p g * grid s u A B C D g ^ 2 =
      s^2 * (u^2 + 2*p (0,0)*p (0,1)*((u-A)^2-u^2) + 2*p (0,0)*p (1,0)*((u-B)^2-u^2) +
        2*p (0,1)*p (1,1)*((u-C)^2-u^2) + 2*p (1,0)*p (1,1)*((u-D)^2-u^2)) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, grid, Efficiency.prob_grid]
  have h : u^2 = (p (0,0) + p (1,1) + (p (0,1) + p (1,0)))^2 * u^2 := by rw [hs]; ring
  linear_combination -s^2 * h

private theorem lift_pos {p : Hap → ℝ} (hp : InteriorSimplex p)
    (hs : p (0,0) + p (1,1) + (p (0,1) + p (1,0)) = 1) (s : ℝ) (hs0 : 0 ≤ s)
    (ht : 1-2*theta p = s * (1-theta p)) (u z : ℝ) (lo : -1/2 ≤ z) (hi : z ≤ 1/2) :
    Squad p ≤ s^2 * cost (2*(p (0,0)+p (1,1))*p (0,1)) (2*(p (0,0)+p (1,1))*p (1,0)) u z := by
  let q := fun _ : Fin 1 => hapVec (1/2+z) 1 0 (1/2+z)
  let w := domW (theta p) q (fun _ => s)
  have hw : w ∈ Kquad (theta p) := by
    left
    refine ⟨1,q,fun _ => s, ?_,fun _ => hs0,rfl⟩
    rintro _ ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [q, hapVec] <;> constructor <;> linarith
  let A := (1/2-z)^2
  let B := (1/2+z)^2
  have hx : Wvec (theta p) (grid s u A B A B) = vEpi (theta p) - w := by
    rw [grid_contrast]
    funext i
    fin_cases i <;> simp [w,domW,vEpi,q,hapVec,A,B,ht] <;> ring
  apply (squad_le_lift hp hw _ hx).trans_eq
  rw [grid_cost _ _ _ _ _ _ _ hs]
  unfold A B cost
  ring

private theorem lift_neg {p : Hap → ℝ} (hp : InteriorSimplex p)
    (hs : p (0,0) + p (1,1) + (p (0,1) + p (1,0)) = 1) (s : ℝ) (hs0 : 0 ≤ s)
    (ht : 1-2*theta p = -s * theta p) (u z : ℝ) (lo : -1/2 ≤ z) (hi : z ≤ 1/2) :
    Squad p ≤ s^2 * cost (2*(p (0,1)+p (1,0))*p (0,0)) (2*(p (0,1)+p (1,0))*p (1,1)) u z := by
  let q := fun _ : Fin 1 => hapVec 1 (1/2+z) (1/2+z) 0
  let w := -domW (theta p) q (fun _ => s)
  have hw : w ∈ Kquad (theta p) := by
    right
    change -w ∈ KquadPlus (theta p)
    rw [show -w = domW (theta p) q (fun _ => s) by simp [w]]
    refine ⟨1,q,fun _ => s, ?_,fun _ => hs0,rfl⟩
    rintro _ ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [q, hapVec] <;> constructor <;> linarith
  let A := (1/2-z)^2
  let B := (1/2+z)^2
  have hx : Wvec (theta p) (grid (-s) u A A B B) = vEpi (theta p) - w := by
    rw [grid_contrast]
    funext i
    fin_cases i <;> simp [w,domW,vEpi,q,hapVec,A,B,ht] <;> ring
  apply (squad_le_lift hp hw _ hx).trans_eq
  rw [grid_cost _ _ _ _ _ _ _ hs]
  unfold A B cost
  ring


private def envelope (p : Hap → ℝ) : ℝ :=
  max (cap (p (0,0)*p (1,1)) (2*(p (0,0)+p (1,1))*p (0,1)) (2*(p (0,0)+p (1,1))*p (1,0)))
      (cap (p (0,1)*p (1,0)) (2*(p (0,1)+p (1,0))*p (0,0)) (2*(p (0,1)+p (1,0))*p (1,1)))

private theorem envelope_cont : Continuous envelope := by
  unfold envelope cap cost
  fun_prop

private theorem sum_eq {p : Hap → ℝ} (hp : InteriorSimplex p) :
    p (0,0)+p (1,1)+(p (0,1)+p (1,0)) = 1 := by
  have hs := hp.2
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hs
  linarith

private theorem bounded {p : Hap → ℝ} (hp : InteriorSimplex p) : Squad p ≤ envelope p := by
  have ha := hp.1 (0,0)
  have hb := hp.1 (0,1)
  have hc := hp.1 (1,0)
  have hd := hp.1 (1,1)
  have hs := sum_eq hp
  obtain ⟨hr,hr',hP,hQ,ht⟩ := masses ha.le hb.le hc.le hd.le hs
  obtain ⟨hr2,hr2',hP2,hQ2,ht2⟩ := masses hb.le ha.le hd.le hc.le (by linarith)
  unfold envelope
  rcases le_total (p (0,0)*p (1,1)) (p (0,1)*p (1,0)) with h|h
  · let s := (p (0,1)*p (1,0)-p (0,0)*p (1,1)) / (p (0,1)*p (1,0))
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr h) hr2
    have hs1 : s ≤ 1 - p (0,0)*p (1,1) := by
      apply (div_le_iff₀ (mul_pos hb hc)).mpr
      linarith only [mul_le_of_le_one_right hr hr2']
    refine le_max_of_le_left (cost_cap hr hP hQ ht hs0 hs1 (lift_pos hp hs s hs0 ?_))
    unfold s theta
    field_simp
    ring
  · let s := (p (0,0)*p (1,1)-p (0,1)*p (1,0)) / (p (0,0)*p (1,1))
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr h) hr
    have hs1 : s ≤ 1 - p (0,1)*p (1,0) := by
      apply (div_le_iff₀ (mul_pos ha hd)).mpr
      linarith only [mul_le_of_le_one_right hr2 hr']
    refine le_max_of_le_right (cost_cap hr2 hP2 hQ2 ht2 hs0 hs1 (lift_neg hp hs s hs0 ?_))
    unfold s theta
    field_simp
    ring

private theorem as_hap (p : Hap → ℝ) :
    p = hapVec (p (0,0)) (p (0,1)) (p (1,0)) (p (1,1)) := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> rfl

end SharpLimit

open SharpLimit Filter in
theorem thm5B_Squad_unique_proof (ps : ℕ → Hap → ℝ) (p : Hap → ℝ)
    (hint : ∀ n, InteriorSimplex (ps n))
    (hp : Filter.Tendsto ps Filter.atTop (nhds p))
    (hlim : Filter.Tendsto (fun n => Squad (ps n)) Filter.atTop (nhds (1 / 64))) :
    p = hapVec (1 / 2) (1 / 4) (1 / 4) 0 ∨ p = hapVec 0 (1 / 4) (1 / 4) (1 / 2) ∨
      p = hapVec (1 / 4) (1 / 2) 0 (1 / 4) ∨ p = hapVec (1 / 4) 0 (1 / 2) (1 / 4) := by
  have hc := tendsto_pi_nhds.mp hp
  have hn (h : Hap) : 0 ≤ p h :=
    ge_of_tendsto (hc h) (Eventually.of_forall fun n => ((hint n).1 h).le)
  have hs : p (0,0)+p (1,1)+(p (0,1)+p (1,0)) = 1 := by
    have ht := ((hc (0,0)).add (hc (1,1))).add ((hc (0,1)).add (hc (1,0)))
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr
      (fun n => (sum_eq (hint n)).symm))
  have he : 1/64 ≤ envelope p := le_of_tendsto_of_tendsto hlim
    ((envelope_cont.tendsto p).comp hp) (Eventually.of_forall fun n => bounded (hint n))
  rcases le_max_iff.mp he with h|h
  · obtain ⟨hz,hb,hc'⟩ := equal_case (hn (0,0)) (hn (0,1)) (hn (1,0)) (hn (1,1)) hs h
    rcases hz with ⟨ha,hd⟩|⟨ha,hd⟩
    · exact Or.inl ((as_hap p).trans (by rw [ha,hb,hc',hd]))
    · exact Or.inr (Or.inl ((as_hap p).trans (by rw [ha,hb,hc',hd])))
  · obtain ⟨hz,ha,hd⟩ := equal_case (hn (0,1)) (hn (0,0)) (hn (1,1)) (hn (1,0)) (by linarith) h
    right
    right
    rcases hz with ⟨hb,hc'⟩|⟨hb,hc'⟩
    · exact Or.inl ((as_hap p).trans (by rw [ha,hb,hc',hd]))
    · exact Or.inr ((as_hap p).trans (by rw [ha,hb,hc',hd]))

end PhantomEpistasis
