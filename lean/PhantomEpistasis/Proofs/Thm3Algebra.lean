-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs.Model
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Theorem 3(2) and the switch-error prefactor of Theorem 3(3): pure algebra
-/

@[expose] public section

namespace PhantomEpistasis

theorem thm3_complementarity_proof (θ I : ℝ) :
    (1 - 2 * θ) ^ 2 + 4 * θ * (1 - θ) = 1 ∧ θ * (1 - θ) * I ^ 2 / 4 ≤ I ^ 2 / 16 ∧
      (I ≠ 0 → (θ * (1 - θ) * I ^ 2 / 4 = I ^ 2 / 16 ↔ θ = 1 / 2)) := by
  have key : I ^ 2 / 16 - θ * (1 - θ) * I ^ 2 / 4 = (1 - 2 * θ) ^ 2 * I ^ 2 / 16 := by ring
  have hnn : 0 ≤ (1 - 2 * θ) ^ 2 * I ^ 2 / 16 := by positivity
  refine ⟨by ring, by linarith, fun hI => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 : (1 - 2 * θ) ^ 2 * I ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · have := pow_eq_zero_iff (two_ne_zero) |>.mp h2
      linarith
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h2) hI
  · subst h
    ring

theorem thm3_switch_prefactor_proof (θ psw θ' : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hpsw0 : 0 ≤ psw)
    (hpsw1 : psw < 1 / 2) (hθ' : θ' = θ * (1 - psw) + (1 - θ) * psw) :
    θ' * (1 - θ') = θ * (1 - θ) + psw * (1 - psw) * (1 - 2 * θ) ^ 2 ∧
      θ * (1 - θ) * (1 - 2 * psw) / (θ' * (1 - θ')) ≤ 1 - 2 * psw ∧
      (θ * (1 - θ) * (1 - 2 * psw) / (θ' * (1 - θ')) = 1 - 2 * psw ↔ θ = 1 / 2 ∨ psw = 0) := by
  have hid : θ' * (1 - θ') = θ * (1 - θ) + psw * (1 - psw) * (1 - 2 * θ) ^ 2 := by
    subst hθ'
    ring
  have hA : 0 < θ * (1 - θ) := mul_pos hθ0 (by linarith)
  have h1p : 0 ≤ 1 - psw := by linarith
  have hE : 0 ≤ psw * (1 - psw) * (1 - 2 * θ) ^ 2 := by positivity
  have hD : 0 < θ' * (1 - θ') := by rw [hid]; linarith
  have hc : 0 < 1 - 2 * psw := by linarith
  refine ⟨hid, ?_, ?_⟩
  · rw [div_le_iff₀ hD, hid]
    nlinarith [mul_nonneg hc.le hE]
  · rw [div_eq_iff hD.ne', hid]
    constructor
    · intro h
      have h0 : (1 - 2 * psw) * (psw * (1 - psw) * (1 - 2 * θ) ^ 2) = 0 := by
        linear_combination -h
      rcases mul_eq_zero.mp h0 with h1 | h1
      · linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · exact Or.inr h3
        · linarith
      · left
        have := pow_eq_zero_iff two_ne_zero |>.mp h2
        linarith
    · rintro (h | h)
      · subst h
        ring
      · subst h
        ring

end PhantomEpistasis
