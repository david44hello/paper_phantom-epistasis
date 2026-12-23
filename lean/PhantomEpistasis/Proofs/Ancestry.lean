-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
public import PhantomEpistasis.Proofs.Dominance
public import PhantomEpistasis.Proofs.AdditivePower

public noncomputable section

namespace PhantomEpistasis
open Finset Matrix

/-- The additive mean is the zero-dominance case, including when the sum is empty. -/
theorem zero_deviation {K : ℕ} (m : ℝ) (β : Fin K → ℝ) :
    addValue m (untaggedAdd β) = domValue m β 0 := by
  funext h ω h' ω'
  simp [addValue, untaggedAdd, domValue, mul_add, sum_add_distrib, add_assoc]

theorem thm6_multi_ancestry_proof {A : Type*} [Fintype A] (ps : A → Hap → ℝ)
    (hps : ∀ a, InteriorSimplex (ps a)) (w : A → ℝ) (hw : ∀ a, 0 < w a) (μ0 α1 α2 : A → ℝ)
    (βAA : ℝ) :
    (∀ a, LD (ps a) ≠ 0 →
        W5 (theta (ps a)) (saturated (μ0 a) (α1 a) (α2 a) 0 0 βAA 0 0 0) /
          (1 - 2 * theta (ps a)) = βAA) ∧
      ((∃ a, LD (ps a) ≠ 0) → 0 < ∑ a, w a * SW5 (ps a)) ∧
      ∀ a (K : ℕ) (law : ChromLaw (Fin K → Fin 2) (ps a)) (m : ℝ) (β : Fin K → ℝ),
        W5 (theta (ps a)) (cellMean law.ν (addValue m (untaggedAdd β))) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hD
    rw [div_eq_iff (Efficiency.phase_ne_zero (hps i) hD)]
    simp [W5, saturated]
    ring
  · rintro ⟨j, hj⟩
    apply sum_pos'
    · intro i _
      rw [thm5B_SW5_proof _ (hps i)]
      exact mul_nonneg (hw i).le (by positivity)
    · refine ⟨j, mem_univ _, mul_pos (hw j) ?_⟩
      rw [thm5B_SW5_proof _ (hps j)]
      have h00 := (hps j).1 (0,0)
      have h11 := (hps j).1 (1,1)
      positivity
  · intro i K law m β
    rw [zero_deviation]
    have h := congrFun (thm4_W_dom_proof (ps i) (hps i) law m β 0) 4
    simpa [Wvec, domW] using h

end PhantomEpistasis
