-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Dominance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
public import PhantomEpistasis.Proofs.Gram
public import PhantomEpistasis.Proofs.Bernoulli
public import PhantomEpistasis.Proofs.Checkerboard

public noncomputable section

namespace PhantomEpistasis
open Finset Matrix

namespace Realization

/-- Matching all four corners and all five contrasts pins down every cell. -/
theorem means_equal (t : ℝ) (μ ν : Cell → ℝ) (hW : Wvec t μ = Wvec t ν)
    (hc : ∀ h : Hap, μ (geno h h) = ν (geno h h)) : μ = ν := by
  have h00 : μ (0,0) = ν (0,0) := hc (0,0)
  have h02 : μ (0,2) = ν (0,2) := hc (0,1)
  have h20 : μ (2,0) = ν (2,0) := hc (1,0)
  have h22 : μ (2,2) = ν (2,2) := hc (1,1)
  have h1 : W1 μ = W1 ν := congrFun hW 0
  have h2 : W2 μ = W2 ν := congrFun hW 1
  have h3 : W3 μ = W3 ν := congrFun hW 2
  have h4 : W4 μ = W4 ν := congrFun hW 3
  have h5 : W5 t μ = W5 t ν := congrFun hW 4
  simp only [W1, W2, W3, W4, W5, h00, h02, h20, h22] at h1 h2 h3 h4 h5
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The fourth coordinate adjusts four arbitrary residuals, with a common offset and scale. -/
theorem corner_offsets (f : Hap → ℝ) :
    ∃ (c A : ℝ) (r : Hap → ℝ), (∀ h, 0 ≤ r h ∧ r h ≤ 1) ∧
      ∀ h, c + 2*A*r h = f h := by
  let B := 1 + ∑ h, |f h|
  have hB : 0 < B := by unfold B; positivity
  refine ⟨-B, B, fun h => (f h+B) / (2*B), ?_, ?_⟩
  · intro h
    have hb : |f h| ≤ B :=
      (single_le_sum (f := fun k => |f k|) (fun _ _ => abs_nonneg _) (mem_univ h)).trans
        (le_add_of_nonneg_left zero_le_one)
    obtain ⟨lo,hi⟩ := abs_le.mp hb
    refine ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr ?_⟩
    linarith
  · intro h
    rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*B ≠ 0)]
    ring

theorem three_coordinates (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (w : Fin 5 → ℝ) (hw : w ∈ Kquad t) :
    ∃ (q : Fin 3 → Hap → ℝ) (d : Fin 3 → ℝ), (∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) ∧
      ((∀ k, 0 ≤ d k) ∨ (∀ k, d k ≤ 0)) ∧ w = domW t q d := by
  obtain ⟨s,u,hs,hu,h5,hG,_⟩ := thm4_gram_proof t ht0 ht1 w hw
  apply thm4_gram_converse_proof t ht0 ht1 w _ s u hs hu h5 hG
  obtain ⟨hp,hm⟩ := thm4_uniform_sign_proof t ht0 ht1 w
  rcases hw with h|h
  · exact .inl (hp h)
  · exact .inr (hm h)

theorem add_coordinate (t : ℝ) (q : Fin 3 → Hap → ℝ) (d : Fin 3 → ℝ)
    (μ : Cell → ℝ) (hq : ∀ k h, 0 ≤ q k h ∧ q k h ≤ 1)
    (hd : (∀ k, 0 ≤ d k) ∨ (∀ k, d k ≤ 0)) :
    ∃ (q' : Fin 4 → Hap → ℝ) (c : ℝ) (a d' : Fin 4 → ℝ), (∀ k h, 0 ≤ q' k h ∧ q' k h ≤ 1) ∧
      ((∀ k, 0 ≤ d' k) ∨ (∀ k, d' k ≤ 0)) ∧ d' 3 = 0 ∧ domW t q' d' = domW t q d ∧
      ∀ h, domDiplotypeMean c a d' q' h h = μ (geno h h) := by
  obtain ⟨c,A,r,hr,he⟩ := corner_offsets (fun h => μ (geno h h) - domDiplotypeMean 0 0 d q h h)
  refine ⟨![q 0, q 1, q 2, r], c, ![0,0,0,A], ![d 0, d 1, d 2, 0], ?_, ?_, rfl, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact hq 0
    · exact hq 1
    · exact hq 2
    · exact hr
  · rcases hd with hd|hd
    · left
      intro i
      fin_cases i <;> simp [hd]
    · right
      intro i
      fin_cases i <;> simp [hd]
  · funext i
    fin_cases i <;> simp [domW, Fin.sum_univ_succ]
  · intro h
    specialize he h
    simp [domDiplotypeMean, Fin.sum_univ_succ] at he ⊢
    linarith only [he]

end Realization

theorem thm4_realize_mean_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (μ : Cell → ℝ)
    (hμ : Wvec (theta p) μ ∈ Kquad (theta p)) :
    ∃ (q : Fin 4 → Hap → ℝ) (μ0 : ℝ) (a d : Fin 4 → ℝ), (∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) ∧
      ((∀ k, 0 ≤ d k) ∨ (∀ k, d k ≤ 0)) ∧ d 3 = 0 ∧
      cellMean (bernoulliLaw p q) (domValue μ0 a d) = μ := by
  obtain ⟨ht0,ht1,_⟩ := Efficiency.theta_bounds hp
  obtain ⟨q,d,hq,hd,hW⟩ := Realization.three_coordinates _ ht0.le ht1.le _ hμ
  obtain ⟨q',c,a,d',hq',hd',hz,hW',hc⟩ := Realization.add_coordinate (theta p) q d μ hq hd
  refine ⟨q',c,a,d',hq',hd',hz,?_⟩
  obtain ⟨hn,hm,hf⟩ := bernoulliLaw_spec_proof p (fun h => (hp.1 h).le) q' hq'
  let law : ChromLaw (Fin 4 → Fin 2) p := ⟨bernoulliLaw p q',hn,hm⟩
  have he : (fun k h => condFreq law.ν p k h) = q' := funext fun k =>
    funext fun h => hf k h (hp.1 h)
  change cellMean law.ν (domValue c a d') = μ
  apply Realization.means_equal (theta p)
  · rw [thm4_W_dom_proof p hp law, he, hW', hW]
  · have H := cellMean_domValue hp law c a d'
    rw [he] at H
    obtain ⟨h00,h02,h20,h22,_⟩ := H
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j
    · exact h00.trans (hc (0,0))
    · exact h02.trans (hc (0,1))
    · exact h20.trans (hc (1,0))
    · exact h22.trans (hc (1,1))

end PhantomEpistasis
