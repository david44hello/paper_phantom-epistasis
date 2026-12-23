-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.Sampling
public import PhantomEpistasis.Proofs.Likelihood
import PhantomEpistasis.Proofs.TraitMixtures
import PhantomEpistasis.Proofs.Moments
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Moments of the genotype frequencies of a sample

The constants depend on the haplotype frequencies only, not on the sample size and not on the law of the trait. -/

public noncomputable section

namespace PhantomEpistasis

open Finset MeasureTheory ProbabilityTheory

namespace Counts

open Sampling Moments Likelihood

variable {Q : Measure Obs} [IsProbabilityMeasure Q] {N : ℕ} {p : Hap → ℝ}

omit [IsProbabilityMeasure Q] in
theorem cells_pos (hp : InteriorSimplex p) (hG : HasGenotypeLaw Q p) (g : Cell) : 0 < Q.real {o | o.1 = g} := by
  rw [hG g]
  exact cell_mass_pos hp g

theorem sample_probability : IsProbabilityMeasure (sampleLaw Q N) := by
  unfold sampleLaw
  infer_instance

theorem integrable_counts (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (f : (Cell → ℕ) → ℝ) : Integrable (fun s => f (count s)) (sampleLaw Q N) :=
  (integral_statistic hQ (fun γ _ => f (tally γ)) fun γ => by
    have := cellsLaw_probability hQ γ
    exact integrable_const _).1

theorem count_sum (s : Fin N → Obs) : ∑ g, (count s g : ℝ) = N := by
  have h := sum_by_cell (genotypes s) fun _ => 1
  simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h.symm

theorem prob_le_one (hp : InteriorSimplex p) (g : Cell) : cellProb p g ≤ 1 := by
  rw [← cell_mass_one hp]
  exact single_le_sum (fun h _ => (cell_mass_pos hp h).le) (mem_univ g)

/-- The first, second and fourth moment of the sample average of a function of the genotype with mean zero. -/
theorem average_moments (hG : HasGenotypeLaw Q p) (φ : Cell → ℝ) (h0 : ∑ g, cellProb p g * φ g = 0) (hN : 1 ≤ N) :
    ∫ s, ∑ g, φ g * ((count s g : ℝ) / N) ∂(sampleLaw Q N) = 0 ∧
      ∫ s, (∑ g, φ g * ((count s g : ℝ) / N)) ^ 2 ∂(sampleLaw Q N) = (∑ g, cellProb p g * φ g ^ 2) / N ∧
      ∫ s, (∑ g, φ g * ((count s g : ℝ) / N)) ^ 4 ∂(sampleLaw Q N) =
        (∑ g, cellProb p g * φ g ^ 4 + 3 * (N - 1) * (∑ g, cellProb p g * φ g ^ 2) ^ 2) / N ^ 3 := by
  have hS : IsProbabilityMeasure (sampleLaw Q N) := sample_probability
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hN
  have hφ : Measurable fun o : Obs => φ o.1 := (finite_domain_measurable φ).comp measurable_fst
  have law (ψ : Cell → ℝ) : ∫ o, ψ o.1 ∂Q = ∑ g, cellProb p g * ψ g := by
    rw [(finite_state_integral_aux Q (fun o : Obs => o.1) measurable_fst ψ).2]
    exact sum_congr rfl fun g _ => by rw [hG g]
  have tr (i : Fin N) (ψ : Cell → ℝ) : ∫ s, ψ (s i).1 ∂(sampleLaw Q N) = ∑ g, cellProb p g * ψ g := by
    have hm : (sampleLaw Q N).map (Function.eval i) = Q := (measurePreserving_eval (fun _ : Fin N => Q) i).map_eq
    have hψ : Measurable fun o : Obs => ψ o.1 := (finite_domain_measurable ψ).comp measurable_fst
    have h := integral_map (μ := sampleLaw Q N) (φ := Function.eval i) (f := fun o : Obs => ψ o.1) (measurable_pi_apply i).aemeasurable hψ.aestronglyMeasurable
    rw [hm, law] at h
    exact h.symm
  let z : Fin N → (Fin N → Obs) → ℝ := fun i s => φ (s i).1
  have hz (i : Fin N) : Measurable (z i) := hφ.comp (measurable_pi_apply i)
  have hind : iIndepFun z (sampleLaw Q N) := iIndepFun_pi (X := fun _ (o : Obs) => φ o.1) fun _ => hφ.aemeasurable
  have h4 (i : Fin N) : MemLp (z i) 4 (sampleLaw Q N) := MemLp.of_bound (hz i).aestronglyMeasurable (∑ g, |φ g|)
    (Filter.Eventually.of_forall fun s => single_le_sum (f := fun g => |φ g|) (fun g _ => abs_nonneg _) (mem_univ (s i).1))
  have hb := block_sum z hind hz univ (∑ g, cellProb p g * φ g ^ 2) (∑ g, cellProb p g * φ g ^ 4) (fun i _ => h4 i) (fun i _ => (tr i φ).trans h0)
    (fun i _ => tr i fun g => φ g ^ 2) fun i _ => tr i fun g => φ g ^ 4
  have e (s : Fin N → Obs) : ∑ g, φ g * ((count s g : ℝ) / N) = (∑ i, z i s) / N := by
    rw [show ∑ i, z i s = ∑ g, (tally (genotypes s) g : ℝ) * φ g from sum_by_cell (genotypes s) φ, sum_div]
    exact sum_congr rfl fun g _ => by
      change φ g * ((tally (genotypes s) g : ℝ) / N) = _
      ring
  have hcard : (#(univ : Finset (Fin N)) : ℝ) = N := by simp
  simp_rw [e, div_pow]
  rw [integral_div, integral_div, integral_div, hb.a1, hb.a2, hb.a4, hcard]
  refine ⟨zero_div _, ?_, ?_⟩ <;> field_simp

/-- The deviation of the observed from the true cell frequency. -/
@[expose] def dev (p : Hap → ℝ) (N : ℕ) (n : Cell → ℕ) (g : Cell) : ℝ := n g / N - cellProb p g

theorem dev_average (hp : InteriorSimplex p) (hN : 1 ≤ N) (s : Fin N → Obs) (φ : Cell → ℝ) (h0 : ∑ g, cellProb p g * φ g = 0) :
    ∑ g, φ g * dev p N (count s) g = ∑ g, φ g * ((count s g : ℝ) / N) := by
  have h : ∑ g, φ g * cellProb p g = 0 := by
    rw [← h0]
    exact sum_congr rfl fun g _ => mul_comm _ _
  simp only [dev, mul_sub, sum_sub_distrib, h, sub_zero]

theorem dev_moments (hp : InteriorSimplex p) (hG : HasGenotypeLaw Q p) (hN : 1 ≤ N) (g : Cell) :
    ∫ s, dev p N (count s) g ^ 2 ∂(sampleLaw Q N) ≤ 1 / N ∧ ∫ s, dev p N (count s) g ^ 4 ∂(sampleLaw Q N) ≤ 4 / N ^ 2 := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hP := cell_mass_pos hp g
  have hP1 := prob_le_one hp g
  let φ : Cell → ℝ := fun h => (if h = g then 1 else 0) - cellProb p g
  have h0 : ∑ h, cellProb p h * φ h = 0 := by
    simp only [φ, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, ← sum_mul, cell_mass_one hp, one_mul, sub_self]
  have e (s : Fin N → Obs) : dev p N (count s) g = ∑ h, φ h * ((count s h : ℝ) / N) := by
    simp only [φ, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, ← mul_sum, ← sum_div, count_sum, div_self hN0.ne', mul_one, dev]
  have hφ (h : Cell) : φ h ^ 2 ≤ 1 := by
    simp only [φ]
    split_ifs <;> nlinarith
  have hv0 : 0 ≤ ∑ h, cellProb p h * φ h ^ 2 := sum_nonneg fun h _ => mul_nonneg (cell_mass_pos hp h).le (sq_nonneg _)
  have hv1 : ∑ h, cellProb p h * φ h ^ 2 ≤ 1 := by
    rw [← cell_mass_one hp]
    exact sum_le_sum fun h _ => mul_le_of_le_one_right (cell_mass_pos hp h).le (hφ h)
  have hm1 : ∑ h, cellProb p h * φ h ^ 4 ≤ 1 := by
    rw [← cell_mass_one hp]
    exact sum_le_sum fun h _ => mul_le_of_le_one_right (cell_mass_pos hp h).le (by nlinarith [hφ h, sq_nonneg (φ h)])
  obtain ⟨_, m2, m4⟩ := average_moments (N := N) hG φ h0 hN
  simp_rw [e]
  rw [m2, m4]
  refine ⟨by gcongr, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : (∑ h, cellProb p h * φ h ^ 2) ^ 2 ≤ 1 := by nlinarith
  have h1 : ∑ h, cellProb p h * φ h ^ 4 + 3 * ((N : ℝ) - 1) * (∑ h, cellProb p h * φ h ^ 2) ^ 2 ≤ 4 * N := by nlinarith
  calc _ ≤ 4 * (N : ℝ) * N ^ 2 := by gcongr
    _ = 4 * N ^ 3 := by ring

/-! ## Bounds with constants that depend on `p` only -/

theorem chiSq_eq (n : Cell → ℕ) : (chiSq p fun g => (n g : ℝ) / N) = ∑ g, dev p N n g ^ 2 / cellProb p g := rfl

theorem chiSq_moments (hp : InteriorSimplex p) (hG : HasGenotypeLaw Q p) (hN : 1 ≤ N) :
    ∫ s, chiSq p (fun g => (count s g : ℝ) / N) ∂(sampleLaw Q N) ≤ (∑ g, 1 / cellProb p g) / N ∧
      ∫ s, chiSq p (fun g => (count s g : ℝ) / N) ^ 2 ∂(sampleLaw Q N) ≤ (36 * ∑ g, 1 / cellProb p g ^ 2) / N ^ 2 := by
  have hQ := cells_pos hp hG
  have hP := cell_mass_pos hp
  constructor
  · simp_rw [chiSq_eq]
    rw [integral_finsetSum _ fun g _ => integrable_counts hQ fun n => dev p N n g ^ 2 / cellProb p g, sum_div]
    refine sum_le_sum fun g _ => ?_
    rw [integral_div, div_right_comm]
    exact div_le_div_of_nonneg_right (dev_moments hp hG hN g).1 (hP g).le
  · have hle (s : Fin N → Obs) : chiSq p (fun g => (count s g : ℝ) / N) ^ 2 ≤ ∑ g, 9 * (dev p N (count s) g ^ 4 / cellProb p g ^ 2) := by
      rw [chiSq_eq]
      have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset Cell)) (f := fun g => dev p N (count s) g ^ 2 / cellProb p g)
      have hc : (#(univ : Finset Cell) : ℝ) = 9 := by simp
      rw [hc] at h
      refine h.trans (le_of_eq ?_)
      rw [mul_sum]
      exact sum_congr rfl fun g _ => by rw [div_pow]; ring
    refine (integral_mono (integrable_counts hQ fun n => chiSq p (fun g => (n g : ℝ) / N) ^ 2)
      (integrable_counts hQ fun n => ∑ g, 9 * (dev p N n g ^ 4 / cellProb p g ^ 2)) hle).trans ?_
    rw [integral_finsetSum _ fun g _ => integrable_counts hQ fun n => 9 * (dev p N n g ^ 4 / cellProb p g ^ 2), mul_sum, sum_div]
    refine sum_le_sum fun g _ => ?_
    rw [integral_const_mul, integral_div]
    have h := (dev_moments (N := N) hp hG hN g).2
    calc 9 * (_ / cellProb p g ^ 2) ≤ 9 * (4 / (N : ℝ) ^ 2 / cellProb p g ^ 2) := by gcongr
      _ = 36 * (1 / cellProb p g ^ 2) / N ^ 2 := by ring

/-- An empty cell is a large deviation, so its probability is `O(1/N²)`. -/
theorem unfilled (hp : InteriorSimplex p) (hG : HasGenotypeLaw Q p) (hN : 1 ≤ N) :
    1 - (sampleLaw Q N).real (filled N) ≤ (4 * ∑ g, 1 / cellProb p g ^ 4) / N ^ 2 := by
  have hS : IsProbabilityMeasure (sampleLaw Q N) := sample_probability
  have hQ := cells_pos hp hG
  have hP := cell_mass_pos hp
  have hm : MeasurableSet (filled N) := by
    rw [filled_eq]
    exact measurableSet_genotypes _
  rw [← probReal_compl_eq_one_sub hm, ← integral_indicator_one hm.compl]
  have hle (s : Fin N → Obs) : (filled N)ᶜ.indicator (1 : (Fin N → Obs) → ℝ) s ≤ ∑ g, dev p N (count s) g ^ 4 / cellProb p g ^ 4 := by
    have hn (g : Cell) : 0 ≤ dev p N (count s) g ^ 4 / cellProb p g ^ 4 := div_nonneg (by positivity) (pow_pos (hP g) 4).le
    by_cases hs : s ∈ filled N
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hs)]
      exact sum_nonneg fun g _ => hn g
    · rw [Set.indicator_of_mem hs]
      have hs' : ∃ g, count s g = 0 := by
        by_contra hcon
        exact hs fun g => Nat.one_le_iff_ne_zero.mpr fun h => hcon ⟨g, h⟩
      obtain ⟨g, hg⟩ := hs'
      have h1 : dev p N (count s) g ^ 4 / cellProb p g ^ 4 = 1 := by
        rw [dev, hg, Nat.cast_zero, zero_div, zero_sub, ← div_pow, neg_div, div_self (hP g).ne']
        norm_num
      rw [Pi.one_apply, ← h1]
      exact single_le_sum (f := fun g => dev p N (count s) g ^ 4 / cellProb p g ^ 4) (fun g _ => hn g) (mem_univ g)
  refine (integral_mono ((integrable_const (1 : ℝ)).indicator hm.compl) (integrable_counts hQ fun n => ∑ g, dev p N n g ^ 4 / cellProb p g ^ 4) hle).trans ?_
  rw [integral_finsetSum _ fun g _ => integrable_counts hQ fun n => dev p N n g ^ 4 / cellProb p g ^ 4, mul_sum, sum_div]
  refine sum_le_sum fun g _ => ?_
  rw [integral_div]
  have h := (dev_moments (N := N) hp hG hN g).2
  calc _ / cellProb p g ^ 4 ≤ 4 / (N : ℝ) ^ 2 / cellProb p g ^ 4 := by gcongr
    _ = 4 * (1 / cellProb p g ^ 4) / N ^ 2 := by ring

end Counts

end PhantomEpistasis
