-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Sampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The variance of the estimated invariants -/

public noncomputable section

namespace PhantomEpistasis

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Sampling

variable {Q : Measure Obs} [IsProbabilityMeasure Q] {N : ℕ}

theorem cellLaw_memLp (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) {r : ENNReal} (h : MemLp (fun o : Obs => o.2) r Q) (g : Cell) : MemLp (fun v => v) r (cellLaw Q g) := by
  rw [cellLaw]
  refine (memLp_map_measure_iff (g := fun v : ℝ => v) measurable_id.aestronglyMeasurable measurable_snd.aemeasurable).mpr ?_
  exact (h.restrict _).smul_measure (ENNReal.inv_ne_top.mpr (cell_ne_zero hQ))

/-- The combination `∑_g c_g μ̂_g` of sample means as a function of the trait values. -/
@[expose] def combination (c : Cell → ℝ) (γ : Fin N → Cell) (y : Fin N → ℝ) : ℝ := ∑ i, c (γ i) / tally γ (γ i) * y i

omit [IsProbabilityMeasure Q] in
theorem combination_eq (c : Cell → ℝ) (s : Fin N → Obs) : ∑ g, c g * sampleMean s g = combination c (genotypes s) (traits s) := by
  unfold combination
  have h (i : Fin N) : c (genotypes s i) / tally (genotypes s) (genotypes s i) * traits s i =
      ∑ g, if genotypes s i = g then c g / tally (genotypes s) g * traits s i else 0 := by simp
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [← sum_filter, ← mul_sum, sampleMean, mul_div_assoc', div_mul_eq_mul_div]
  rfl

theorem eval_mean (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (γ : Fin N → Cell) (i : Fin N) : ∫ y, y i ∂(cellsLaw Q γ) = popMean Q (γ i) := by
  have hprob := fun i => cellLaw_probability hQ (γ i)
  have hmap := (measurePreserving_eval (fun i => cellLaw Q (γ i)) i).map_eq
  rw [popMean, ← hmap]
  exact (integral_map (μ := Measure.pi fun i => cellLaw Q (γ i)) (f := fun v : ℝ => v) (measurable_pi_apply i).aemeasurable
    (measurable_id.aestronglyMeasurable (f := fun v : ℝ => v))).symm

theorem combination_moments (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (hL2 : MemLp (fun o : Obs => o.2) 2 Q) (c : Cell → ℝ) (γ : Fin N → Cell) :
    MemLp (combination c γ) 2 (cellsLaw Q γ) ∧ ((∀ g, 1 ≤ tally γ g) → ∫ y, combination c γ y ∂(cellsLaw Q γ) = ∑ g, c g * popMean Q g ∧
      Var[combination c γ; cellsLaw Q γ] = ∑ g, c g ^ 2 * (popVar Q g / tally γ g)) := by
  have hprob := fun i => cellLaw_probability hQ (γ i)
  have hall := cellsLaw_probability hQ γ
  have hy (i : Fin N) : MemLp (fun y : Fin N → ℝ => y i) 2 (cellsLaw Q γ) :=
    (cellLaw_memLp hQ hL2 (γ i)).comp_measurePreserving (measurePreserving_eval (fun i => cellLaw Q (γ i)) i)
  refine ⟨memLp_finsetSum _ fun i _ => (hy i).const_mul _, fun hγ => ⟨?_, ?_⟩⟩
  · unfold combination
    rw [integral_finsetSum _ fun i _ => ((hy i).integrable one_le_two).const_mul _]
    simp_rw [integral_const_mul, eval_mean hQ]
    rw [sum_by_cell γ fun g => c g / tally γ g * popMean Q g]
    refine sum_congr rfl fun g _ => ?_
    have : (tally γ g : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp (hγ g)
    field_simp
  · have hX (i : Fin N) : MemLp (fun v : ℝ => c (γ i) / tally γ (γ i) * v) 2 (cellLaw Q (γ i)) := (cellLaw_memLp hQ hL2 (γ i)).const_mul _
    have h := variance_sum_pi hX
    have e : combination c γ = ∑ i, fun y : Fin N → ℝ => c (γ i) / tally γ (γ i) * y i := by
      funext y
      rw [Finset.sum_apply]
      rfl
    have hv (i : Fin N) : Var[fun v : ℝ => c (γ i) / tally γ (γ i) * v; cellLaw Q (γ i)] = (c (γ i) / tally γ (γ i)) ^ 2 * popVar Q (γ i) :=
      variance_const_mul _ (fun v => v) _
    rw [e, cellsLaw, h, sum_congr rfl fun i _ => hv i]
    rw [sum_by_cell γ fun g => (c g / tally γ g) ^ 2 * popVar Q g]
    refine sum_congr rfl fun g _ => ?_
    have : (tally γ g : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp (hγ g)
    field_simp

/-- The coefficients of the five invariants in the nine cell means. -/
theorem contrast_combination (θ : ℝ) (u : Fin 5 → ℝ) (x : Cell → ℝ) : u ⬝ᵥ Wvec θ x = ∑ g, (u ᵥ* Lmat θ) g * x g := by
  rw [← contrast_action, dotProduct_mulVec]
  rfl

/-- The coefficients of `W₅(θ)`. -/
@[expose] def fifth (θ : ℝ) : Cell → ℝ := Pi.single 4 1 ᵥ* Lmat θ

theorem fifth_sum (θ : ℝ) (x : Cell → ℝ) : W5 θ x = ∑ g, fifth θ g * x g := by
  rw [fifth, ← contrast_combination, single_dotProduct]
  simp [Wvec]

theorem fifth_eq (θ : ℝ) (g : Cell) : fifth θ g = W5 θ (Pi.single g 1) := by
  rw [fifth_sum]
  simp [Pi.single_apply]

theorem fifth_square (θ : ℝ) (σ2 n : Cell → ℝ) : ∑ g, fifth θ g ^ 2 * (σ2 g / n g) = Vpheno σ2 θ n := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, fifth_eq]
  simp [W5, Vpheno, Pi.single_apply]
  ring

theorem W5_shift (θ t : ℝ) (x : Cell → ℝ) : W5 t x = W5 θ x - (t - θ) * IAA x / 2 := by
  unfold W5 IAA
  ring

theorem W5_combination (t : (Cell → ℕ) → ℝ) (s : Fin N → Obs) :
    W5 (t (count s)) (sampleMean s) = combination (fifth (t (tally (genotypes s)))) (genotypes s) (traits s) := by
  rw [fifth_sum, combination_eq]
  rfl

end Sampling

open Sampling

theorem thm5A_given_counts_proof (Q : Measure Obs) [IsProbabilityMeasure Q] (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (hL2 : MemLp (fun o : Obs => o.2) 2 Q) (N : ℕ)
    (n : Cell → ℕ) (hn : ∀ g, 1 ≤ n g) (hN : ∑ g, n g = N) (t : (Cell → ℕ) → ℝ) (θ : ℝ) :
    (∀ g, ∫ s, sampleMean s g ∂(sampleLaw Q N)[|countsAre N n] = popMean Q g ∧
        cov[fun s => sampleMean s g - popMean Q g, fun s => t (count s); (sampleLaw Q N)[|countsAre N n]] = 0) ∧
      ∫ s, W5 (t (count s)) (sampleMean s) ∂(sampleLaw Q N)[|countsAre N n] = W5 θ (popMean Q) - (t n - θ) * IAA (popMean Q) / 2 ∧
      Var[fun s => W5 (t (count s)) (sampleMean s); (sampleLaw Q N)[|countsAre N n]] = Vpheno (popVar Q) (t n) (fun g => n g) := by
  have hΓ := countsAre_ne_zero hQ n hN
  have hP := conditional_probability hΓ
  rw [countsAre_eq]
  have pos {γ : Fin N → Cell} (hγ : γ ∈ {γ | tally γ = n}) (g : Cell) : 1 ≤ tally γ g := by
    rw [show tally γ = n from hγ]
    exact hn g
  refine ⟨fun g => ⟨?_, ?_⟩, ?_⟩
  · have h := (constant_moments hQ {γ | tally γ = n} hΓ (fun γ => combination (Pi.single g 1) γ) (fun γ => (combination_moments hQ hL2 _ γ).1) (popMean Q g)
      (popVar Q g / n g) (fun γ hγ => ?_) (fun γ hγ => ?_)).1
    · rw [← h]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      simp only
      rw [← combination_eq]
      simp [Pi.single_apply]
    · rw [((combination_moments hQ hL2 _ γ).2 (pos hγ)).1]
      simp [Pi.single_apply]
    · rw [((combination_moments hQ hL2 _ γ).2 (pos hγ)).2, ← show tally γ = n from hγ]
      simp [Pi.single_apply]
  · have hc : (fun s : Fin N → Obs => t (count s)) =ᵐ[(sampleLaw Q N)[|genotypes ⁻¹' {γ | tally γ = n}]] fun _ => t n := by
      filter_upwards [ae_event {γ : Fin N → Cell | tally γ = n}] with s hs
      exact congrArg t hs
    rw [covariance, integral_congr_ae hc, integral_const, probReal_univ, one_smul]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hc] with s hs
    simp [hs]
  · have h := constant_moments hQ {γ | tally γ = n} hΓ (fun γ => combination (fifth (t (tally γ))) γ) (fun γ => (combination_moments hQ hL2 _ γ).1)
      (W5 (t n) (popMean Q)) (Vpheno (popVar Q) (t n) fun g => n g) (fun γ hγ => ?_) (fun γ hγ => ?_)
    · simp_rw [W5_combination]
      rw [← W5_shift]
      exact h
    · rw [((combination_moments hQ hL2 _ γ).2 (pos hγ)).1, ← fifth_sum, show tally γ = n from hγ]
    · rw [((combination_moments hQ hL2 _ γ).2 (pos hγ)).2, show tally γ = n from hγ, fifth_square]

theorem thm5A_exact_proof (Q : Measure Obs) [IsProbabilityMeasure Q] (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (hL2 : MemLp (fun o : Obs => o.2) 2 Q) (N : ℕ)
    (hN : 9 ≤ N) (t : (Cell → ℕ) → ℝ) :
    0 < (sampleLaw Q N).real (filled N) ∧
      Var[fun s => W5 (t (count s)) (sampleMean s); (sampleLaw Q N)[|filled N]] =
        ∫ s, Vpheno (popVar Q) (t (count s)) (fun g => count s g) ∂(sampleLaw Q N)[|filled N] +
          IAA (popMean Q) ^ 2 / 4 * Var[fun s => t (count s); (sampleLaw Q N)[|filled N]] := by
  have hΓ := filled_ne_zero hQ hN
  have hP := conditional_probability hΓ
  have hS : IsProbabilityMeasure (sampleLaw Q N) := by unfold sampleLaw; infer_instance
  rw [filled_eq]
  refine ⟨ENNReal.toReal_pos hΓ (measure_ne_top _ _), ?_⟩
  simp_rw [W5_combination]
  rw [(total hQ {γ : Fin N → Cell | ∀ g, 1 ≤ tally γ g} hΓ (fun γ => combination (fifth (t (tally γ))) γ) (fun γ => (combination_moments hQ hL2 _ γ).1)).2]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [ae_event {γ : Fin N → Cell | ∀ g, 1 ≤ tally γ g}] with s hs
    rw [((combination_moments hQ hL2 _ _).2 hs).2, fifth_square]
    rfl
  · have em : (fun s : Fin N → Obs => ∫ y, combination (fifth (t (tally (genotypes s)))) (genotypes s) y ∂(cellsLaw Q (genotypes s)))
        =ᵐ[(sampleLaw Q N)[|genotypes ⁻¹' {γ | ∀ g, 1 ≤ tally γ g}]] fun s => -(IAA (popMean Q) / 2) * t (count s) + W5 0 (popMean Q) := by
      filter_upwards [ae_event {γ : Fin N → Cell | ∀ g, 1 ≤ tally γ g}] with s hs
      rw [((combination_moments hQ hL2 _ _).2 hs).1, ← fifth_sum, W5_shift 0]
      change _ = -(IAA (popMean Q) / 2) * t (tally (genotypes s)) + _
      ring
    have hmeas : AEStronglyMeasurable (fun s : Fin N → Obs => -(IAA (popMean Q) / 2) * t (count s)) (sampleLaw Q N)[|genotypes ⁻¹' {γ | ∀ g, 1 ≤ tally γ g}] :=
      (expect hQ {γ : Fin N → Cell | ∀ g, 1 ≤ tally γ g} (fun γ _ => -(IAA (popMean Q) / 2) * t (tally γ)) fun γ => by
        have := cellsLaw_probability hQ γ
        exact integrable_const _).1.aestronglyMeasurable
    rw [variance_congr em, variance_add_const hmeas, variance_const_mul]
    ring

theorem thm5B_covariance_proof (Q : Measure Obs) [IsProbabilityMeasure Q] (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (hL2 : MemLp (fun o : Obs => o.2) 2 Q) (σ : ℝ)
    (hσ : ∀ g, popVar Q g = σ ^ 2) (N : ℕ) (n : Cell → ℕ) (hn : ∀ g, 1 ≤ n g) (hN : ∑ g, n g = N) (θ : ℝ) (u : Fin 5 → ℝ) :
    Var[fun s => u ⬝ᵥ Wvec θ (sampleMean s); (sampleLaw Q N)[|countsAre N n]] =
      σ ^ 2 * (u ⬝ᵥ ((Lmat θ * diagonal (fun g => ((n g : ℝ))⁻¹) * (Lmat θ)ᵀ) *ᵥ u)) := by
  have hΓ := countsAre_ne_zero hQ n hN
  rw [countsAre_eq]
  simp_rw [contrast_combination, combination_eq]
  have pos {γ : Fin N → Cell} (hγ : γ ∈ {γ | tally γ = n}) (g : Cell) : 1 ≤ tally γ g := by
    rw [show tally γ = n from hγ]
    exact hn g
  rw [(constant_moments hQ {γ | tally γ = n} hΓ (fun γ => combination (u ᵥ* Lmat θ) γ) (fun γ => (combination_moments hQ hL2 _ γ).1)
    (∑ g, (u ᵥ* Lmat θ) g * popMean Q g) (∑ g, (u ᵥ* Lmat θ) g ^ 2 * (popVar Q g / n g)) (fun γ hγ => ((combination_moments hQ hL2 _ γ).2 (pos hγ)).1)
    (fun γ hγ => by rw [((combination_moments hQ hL2 _ γ).2 (pos hγ)).2, show tally γ = n from hγ])).2]
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec]
  unfold dotProduct
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [mulVec_diagonal, hσ, div_eq_mul_inv]
  ring

end PhantomEpistasis
