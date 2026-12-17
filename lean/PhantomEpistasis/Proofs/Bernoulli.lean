-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Independent binary states and their one-coordinate marginals -/
public noncomputable section

namespace PhantomEpistasis
open Finset

private theorem binary_factors {K : ℕ} (g : Fin K → Fin 2 → ℝ)
    (hg : ∀ i, ∑ b, g i b = 1) (k : Fin K) :
    ∑ ω : Fin K → Fin 2, (if ω k = 1 then ∏ i, g i (ω i) else 0) = g k 1 := by
  let v := fun (i : Fin K) (b : Fin 2) => if i = k ∧ b ≠ 1 then 0 else g i b
  have hω (ω : Fin K → Fin 2) :
      (if ω k = 1 then ∏ i, g i (ω i) else 0) = ∏ i, v i (ω i) := by
    by_cases h : ω k = 1
    · simp only [h, ↓reduceIte]
      refine prod_congr rfl ?_
      intro i _
      by_cases hi : i = k
      · simp [v, hi, h]
      · simp [v, hi]
    · simp only [h, ↓reduceIte]
      exact (prod_eq_zero (mem_univ k) (by simp [v, h])).symm
  simp_rw [hω]
  rw [← Fintype.prod_sum (κ := fun _ => Fin 2) v, prod_eq_single k]
  · simp [v]
  · intro i _ hi
    simpa [v, hi] using hg i
  · simp

theorem bernoulliLaw_spec_proof (p : Hap → ℝ) (hp : ∀ h, 0 ≤ p h) {K : ℕ} (q : Fin K → Hap → ℝ)
    (hq : ∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) :
    (∀ h ω, 0 ≤ bernoulliLaw p q h ω) ∧ (∀ h, ∑ ω, bernoulliLaw p q h ω = p h) ∧
      ∀ k h, 0 < p h → condFreq (bernoulliLaw p q) p k h = q k h := by
  let g (h : Hap) (i : Fin K) (b : Fin 2) := if b = 1 then q i h else 1 - q i h
  have hg (h : Hap) (i : Fin K) : ∑ b, g h i b = 1 := by simp [g, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · intro h ω
    apply mul_nonneg (hp h)
    apply prod_nonneg
    intro i _
    split
    · exact (hq i h).1
    · exact sub_nonneg.mpr (hq i h).2
  · intro h
    change ∑ ω : Fin K → Fin 2, p h * ∏ i, g h i (ω i) = p h
    rw [← mul_sum, ← Fintype.prod_sum (κ := fun _ => Fin 2) (g h)]
    simp [hg]
  · intro k h hh
    unfold condFreq bernoulliLaw
    simp_rw [← mul_ite_zero, ← mul_sum]
    rw [binary_factors (g h) (hg h) k, mul_div_cancel_left₀ _ hh.ne']
    simp [g]

end PhantomEpistasis
