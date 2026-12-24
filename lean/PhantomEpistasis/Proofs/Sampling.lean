-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs
public import PhantomEpistasis.Proofs.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Conditioning a sample on its genotypes

Given the genotypes of all individuals the trait values are independent, each with the conditional law of its cell. So the mean and the variance of a
statistic follow from the law of total variance over the finitely many genotype vectors. -/

public noncomputable section

namespace PhantomEpistasis

open Finset MeasureTheory ProbabilityTheory

namespace Sampling

variable {Q : Measure Obs} [IsProbabilityMeasure Q] {N : ℕ}

/-- The genotypes of all individuals. -/
@[expose] def genotypes (s : Fin N → Obs) : Fin N → Cell := fun i => (s i).1

/-- The trait values of all individuals. -/
@[expose] def traits (s : Fin N → Obs) : Fin N → ℝ := fun i => (s i).2

/-- The number of individuals in cell `g` for a genotype vector. -/
@[expose] def tally (γ : Fin N → Cell) (g : Cell) : ℕ := #{i | γ i = g}

/-- The samples with a given genotype vector. -/
@[expose] def atom (γ : Fin N → Cell) : Set (Fin N → Obs) := Set.univ.pi fun i => {o | o.1 = γ i}

/-- The product law of the trait values given the genotypes. -/
@[expose] def cellsLaw (Q : Measure Obs) (γ : Fin N → Cell) : Measure (Fin N → ℝ) := Measure.pi fun i => cellLaw Q (γ i)

/-- The probability of a genotype vector. -/
@[expose] def weight (Q : Measure Obs) (γ : Fin N → Cell) : ℝ := ∏ i, Q.real {o | o.1 = γ i}

theorem measurable_genotypes : Measurable (genotypes (N := N)) := Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)

theorem measurable_traits : Measurable (traits (N := N)) := Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)

theorem measurableSet_cell (g : Cell) : MeasurableSet {o : Obs | o.1 = g} := measurable_fst (measurableSet_singleton g)

theorem measurableSet_genotypes (Γ : Set (Fin N → Cell)) : MeasurableSet (genotypes ⁻¹' Γ) := measurable_genotypes (Set.toFinite Γ).measurableSet

theorem mem_atom {γ : Fin N → Cell} {s : Fin N → Obs} : s ∈ atom γ ↔ genotypes s = γ := by
  simp [atom, genotypes, Set.mem_pi, funext_iff]

theorem measurableSet_atom (γ : Fin N → Cell) : MeasurableSet (atom γ) := MeasurableSet.univ_pi fun i => measurableSet_cell (γ i)

omit [IsProbabilityMeasure Q] in
theorem cell_ne_zero {g : Cell} (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) : Q {o | o.1 = g} ≠ 0 := fun h => (hQ g).ne' (by simp [measureReal_def, h])

theorem cellLaw_probability (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (g : Cell) : IsProbabilityMeasure (cellLaw Q g) := by
  have := cond_isProbabilityMeasure (cell_ne_zero (g := g) hQ)
  exact ⟨by rw [cellLaw, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem cellsLaw_probability (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (γ : Fin N → Cell) : IsProbabilityMeasure (cellsLaw Q γ) := by
  have := fun i => cellLaw_probability hQ (γ i)
  unfold cellsLaw
  infer_instance

/-- On the samples with genotypes `γ`, the trait values have the product law, times the probability of `γ`. -/
theorem atom_law (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (γ : Fin N → Cell) :
    ((sampleLaw Q N).restrict (atom γ)).map traits = (∏ i, Q {o | o.1 = γ i}) • cellsLaw Q γ := by
  have hprob := fun i => cellLaw_probability hQ (γ i)
  have hone (i : Fin N) : (Q.restrict {o | o.1 = γ i}).map Prod.snd = Q {o | o.1 = γ i} • cellLaw Q (γ i) := by
    rw [cellLaw, ProbabilityTheory.cond, Measure.map_smul _ measurable_snd.aemeasurable, smul_smul, ENNReal.mul_inv_cancel (cell_ne_zero hQ) (measure_ne_top _ _), one_smul]
  have hσ (i : Fin N) : SigmaFinite ((Q.restrict {o | o.1 = γ i}).map Prod.snd) := by
    have : IsFiniteMeasure ((Q.restrict {o | o.1 = γ i}).map Prod.snd) := Measure.isFiniteMeasure_map _ _
    infer_instance
  rw [sampleLaw, atom, Measure.restrict_pi_pi]
  change (Measure.pi fun i => Q.restrict {o | o.1 = γ i}).map (fun s i => Prod.snd (s i)) = _
  rw [Measure.pi_map_pi fun i => measurable_snd.aemeasurable]
  refine Measure.pi_eq fun B _ => ?_
  rw [Measure.smul_apply, cellsLaw, Measure.pi_pi, smul_eq_mul, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [hone, Measure.smul_apply, smul_eq_mul]

/-- The integral of a statistic of genotypes and trait values is a finite sum over the genotype vectors. -/
theorem integral_statistic (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (F : (Fin N → Cell) → (Fin N → ℝ) → ℝ) (hF : ∀ γ, Integrable (F γ) (cellsLaw Q γ)) :
    Integrable (fun s => F (genotypes s) (traits s)) (sampleLaw Q N) ∧
      ∫ s, F (genotypes s) (traits s) ∂(sampleLaw Q N) = ∑ γ, weight Q γ * ∫ y, F γ y ∂(cellsLaw Q γ) := by
  classical
  have hsum : (fun s : Fin N → Obs => F (genotypes s) (traits s)) = fun s => ∑ γ, (atom γ).indicator (fun s => F γ (traits s)) s := by
    funext s
    rw [sum_eq_single (genotypes s)]
    · rw [Set.indicator_of_mem (mem_atom.mpr rfl)]
    · intro γ _ hγ
      exact Set.indicator_of_notMem (fun h => hγ (mem_atom.mp h).symm) _
    · simp
  have hint (γ : Fin N → Cell) : Integrable (fun s => F γ (traits s)) ((sampleLaw Q N).restrict (atom γ)) := by
    have h1 : Integrable (F γ) (((sampleLaw Q N).restrict (atom γ)).map traits) := by
      rw [atom_law hQ γ]
      exact (hF γ).smul_measure (ENNReal.prod_ne_top fun i _ => measure_ne_top Q _)
    exact h1.comp_measurable measurable_traits
  have hind (γ : Fin N → Cell) : Integrable ((atom γ).indicator fun s => F γ (traits s)) (sampleLaw Q N) :=
    (integrable_indicator_iff (measurableSet_atom γ)).mpr (hint γ)
  rw [hsum]
  refine ⟨integrable_finsetSum _ fun γ _ => hind γ, ?_⟩
  rw [integral_finsetSum _ fun γ _ => hind γ]
  refine sum_congr rfl fun γ _ => ?_
  have h1 : AEStronglyMeasurable (F γ) (((sampleLaw Q N).restrict (atom γ)).map traits) := by
    rw [atom_law hQ γ]
    exact (hF γ).aestronglyMeasurable.smul_measure _
  rw [integral_indicator (measurableSet_atom γ), ← integral_map measurable_traits.aemeasurable h1, atom_law hQ γ, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_prod]
  rfl

/-- Conditional means given an event of the genotypes: first average over the trait values, then over the genotypes. -/
theorem expect (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (Γ : Set (Fin N → Cell)) (F : (Fin N → Cell) → (Fin N → ℝ) → ℝ)
    (hF : ∀ γ, Integrable (F γ) (cellsLaw Q γ)) :
    Integrable (fun s => F (genotypes s) (traits s)) (sampleLaw Q N)[|genotypes ⁻¹' Γ] ∧
      ∫ s, F (genotypes s) (traits s) ∂(sampleLaw Q N)[|genotypes ⁻¹' Γ] =
        ∫ s, (∫ y, F (genotypes s) y ∂(cellsLaw Q (genotypes s))) ∂(sampleLaw Q N)[|genotypes ⁻¹' Γ] := by
  classical
  have hprob := fun γ => cellsLaw_probability (N := N) hQ γ
  have hE := measurableSet_genotypes Γ
  have hset (G : (Fin N → Cell) → (Fin N → ℝ) → ℝ) (hG : ∀ γ, Integrable (G γ) (cellsLaw Q γ)) :
      ∫ s in genotypes ⁻¹' Γ, G (genotypes s) (traits s) ∂(sampleLaw Q N) = ∑ γ, weight Q γ * if γ ∈ Γ then ∫ y, G γ y ∂(cellsLaw Q γ) else 0 := by
    rw [← integral_indicator hE]
    have h := (integral_statistic hQ (fun γ => if γ ∈ Γ then G γ else 0) (fun γ => by split_ifs; exacts [hG γ, integrable_zero _ _ _])).2
    have e : (genotypes ⁻¹' Γ).indicator (fun s => G (genotypes s) (traits s)) =
        fun s : Fin N → Obs => (if genotypes s ∈ Γ then G (genotypes s) else 0) (traits s) := by
      funext s
      by_cases hs : genotypes s ∈ Γ
      · rw [Set.indicator_of_mem (show s ∈ genotypes ⁻¹' Γ from hs), ite_eq_left hs]
      · rw [Set.indicator_of_notMem (show s ∉ genotypes ⁻¹' Γ from hs), ite_eq_right hs]
        rfl
    rw [e, h]
    refine sum_congr rfl fun γ _ => ?_
    split_ifs <;> simp
  have hm := hset (fun γ _ => ∫ y, F γ y ∂(cellsLaw Q γ)) (fun γ => integrable_const _)
  constructor
  · by_cases h0 : (sampleLaw Q N) (genotypes ⁻¹' Γ) = 0
    · rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr h0, smul_zero]
      exact integrable_zero_measure
    · exact ((integral_statistic hQ F hF).1.restrict).smul_measure (ENNReal.inv_ne_top.mpr h0)
  · rw [ProbabilityTheory.cond, integral_smul_measure, integral_smul_measure, hset F hF, hm]
    congr 1
    refine sum_congr rfl fun γ _ => ?_
    simp

/-- The law of total variance for a statistic of genotypes and trait values, given an event of the genotypes. -/
theorem total (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (Γ : Set (Fin N → Cell)) (hΓ : (sampleLaw Q N) (genotypes ⁻¹' Γ) ≠ 0)
    (F : (Fin N → Cell) → (Fin N → ℝ) → ℝ) (hF : ∀ γ, MemLp (F γ) 2 (cellsLaw Q γ)) :
    MemLp (fun s => F (genotypes s) (traits s)) 2 (sampleLaw Q N)[|genotypes ⁻¹' Γ] ∧
      Var[fun s => F (genotypes s) (traits s); (sampleLaw Q N)[|genotypes ⁻¹' Γ]] =
        ∫ s, Var[F (genotypes s); cellsLaw Q (genotypes s)] ∂(sampleLaw Q N)[|genotypes ⁻¹' Γ] +
          Var[fun s => ∫ y, F (genotypes s) y ∂(cellsLaw Q (genotypes s)); (sampleLaw Q N)[|genotypes ⁻¹' Γ]] := by
  have hprob := fun γ => cellsLaw_probability (N := N) hQ γ
  have hP : IsProbabilityMeasure (sampleLaw Q N)[|genotypes ⁻¹' Γ] := by
    have : IsProbabilityMeasure (sampleLaw Q N) := by unfold sampleLaw; infer_instance
    exact cond_isProbabilityMeasure hΓ
  have lp (G : (Fin N → Cell) → (Fin N → ℝ) → ℝ) (hG : ∀ γ, MemLp (G γ) 2 (cellsLaw Q γ)) :
      MemLp (fun s => G (genotypes s) (traits s)) 2 (sampleLaw Q N)[|genotypes ⁻¹' Γ] :=
    (memLp_two_iff_integrable_sq (expect hQ Γ G fun γ => (hG γ).integrable one_le_two).1.aestronglyMeasurable).mpr
      (expect hQ Γ (fun γ y => G γ y ^ 2) fun γ => (hG γ).integrable_sq).1
  have onlyG (G : (Fin N → Cell) → ℝ) : Integrable (fun s => G (genotypes s)) (sampleLaw Q N)[|genotypes ⁻¹' Γ] :=
    (expect hQ Γ (fun γ _ => G γ) fun γ => integrable_const _).1
  have hT := lp F hF
  have hM := lp (fun γ _ => ∫ y, F γ y ∂(cellsLaw Q γ)) fun γ => memLp_const _
  have hvar (γ : Fin N → Cell) : Var[F γ; cellsLaw Q γ] = ∫ y, F γ y ^ 2 ∂(cellsLaw Q γ) - (∫ y, F γ y ∂(cellsLaw Q γ)) ^ 2 := variance_eq_sub (hF γ)
  refine ⟨hT, ?_⟩
  rw [variance_eq_sub hT, variance_eq_sub hM]
  simp_rw [hvar]
  rw [integral_sub (onlyG fun γ => ∫ y, F γ y ^ 2 ∂(cellsLaw Q γ)) (onlyG fun γ => (∫ y, F γ y ∂(cellsLaw Q γ)) ^ 2)]
  have e1 := (expect hQ Γ F fun γ => (hF γ).integrable one_le_two).2
  have e2 := (expect hQ Γ (fun γ y => F γ y ^ 2) fun γ => (hF γ).integrable_sq).2
  simp only [Pi.pow_apply]
  rw [e1, e2]
  ring

/-! ## Genotype vectors with given cell counts -/

theorem sum_by_cell (γ : Fin N → Cell) (f : Cell → ℝ) : ∑ i, f (γ i) = ∑ g, tally γ g * f g := by
  have h (i : Fin N) : f (γ i) = ∑ g, if γ i = g then f g else 0 := by simp
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

/-- Every vector of counts with sum `N` is the tally of some genotype vector. -/
theorem exists_tally (n : Cell → ℕ) (hN : ∑ g, n g = N) : ∃ γ : Fin N → Cell, tally γ = n := by
  have hcard : Fintype.card (Σ g : Cell, Fin (n g)) = N := by simp [hN]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => (e.symm i).1, ?_⟩
  funext g
  have h : #{i : Fin N | (e.symm i).1 = g} = #(univ.map (Function.Embedding.sigmaMk (β := fun g => Fin (n g)) g)) := by
    refine card_bij (fun i _ => e.symm i) ?_ ?_ ?_
    · intro i hi
      have hi' : (e.symm i).1 = g := by simpa using hi
      rcases hx : e.symm i with ⟨a, b⟩
      rw [hx] at hi'
      subst hi'
      simp
    · intro a _ b _ hab
      exact e.symm.injective hab
    · intro b hb
      obtain ⟨c, _, rfl⟩ := mem_map.mp hb
      exact ⟨e ⟨g, c⟩, by simp, by simp⟩
  change #{i : Fin N | (e.symm i).1 = g} = n g
  rw [h]
  simp

/-- An event of the genotypes that contains a genotype vector has positive probability. -/
theorem event_ne_zero (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) {Γ : Set (Fin N → Cell)} {γ : Fin N → Cell} (hγ : γ ∈ Γ) :
    (sampleLaw Q N) (genotypes ⁻¹' Γ) ≠ 0 := by
  have hsub : atom γ ⊆ genotypes ⁻¹' Γ := fun s hs => by
    rw [Set.mem_preimage, mem_atom.mp hs]
    exact hγ
  refine fun h => ?_
  have h0 := measure_mono_null hsub h
  rw [atom, sampleLaw, Measure.pi_pi, prod_eq_zero_iff] at h0
  obtain ⟨i, _, hi⟩ := h0
  exact cell_ne_zero hQ hi

theorem countsAre_eq (n : Cell → ℕ) : countsAre N n = genotypes ⁻¹' {γ | tally γ = n} := rfl

theorem filled_eq : filled N = genotypes ⁻¹' {γ | ∀ g, 1 ≤ tally γ g} := rfl

theorem countsAre_ne_zero (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (n : Cell → ℕ) (hN : ∑ g, n g = N) : (sampleLaw Q N) (genotypes ⁻¹' {γ | tally γ = n}) ≠ 0 := by
  obtain ⟨γ, hγ⟩ := exists_tally n hN
  exact event_ne_zero hQ hγ

theorem filled_ne_zero (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (hN : 9 ≤ N) : (sampleLaw Q N) (genotypes ⁻¹' {γ | ∀ g, 1 ≤ tally γ g}) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨γ, hγ⟩ := exists_tally (N := 9 + m) (fun g : Cell => if g = (0, 0) then 1 + m else 1) (by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp
    omega)
  refine event_ne_zero hQ (γ := γ) fun g => ?_
  rw [hγ]
  change 1 ≤ if g = (0, 0) then 1 + m else 1
  split_ifs <;> omega

/-- Almost every sample lies in the conditioning event. -/
theorem ae_event (Γ : Set (Fin N → Cell)) : ∀ᵐ s ∂(sampleLaw Q N)[|genotypes ⁻¹' Γ], genotypes s ∈ Γ := ae_cond_mem (measurableSet_genotypes Γ)

theorem conditional_probability {Γ : Set (Fin N → Cell)} (hΓ : (sampleLaw Q N) (genotypes ⁻¹' Γ) ≠ 0) :
    IsProbabilityMeasure (sampleLaw Q N)[|genotypes ⁻¹' Γ] := by
  have : IsProbabilityMeasure (sampleLaw Q N) := by unfold sampleLaw; infer_instance
  exact cond_isProbabilityMeasure hΓ

/-- If the conditional mean and variance given the genotypes are the same numbers for all genotype vectors of an event, they are the mean and the variance
given the event. -/
theorem constant_moments (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (Γ : Set (Fin N → Cell)) (hΓ : (sampleLaw Q N) (genotypes ⁻¹' Γ) ≠ 0)
    (F : (Fin N → Cell) → (Fin N → ℝ) → ℝ) (hF : ∀ γ, MemLp (F γ) 2 (cellsLaw Q γ)) (m v : ℝ) (hm : ∀ γ ∈ Γ, ∫ y, F γ y ∂(cellsLaw Q γ) = m)
    (hv : ∀ γ ∈ Γ, Var[F γ; cellsLaw Q γ] = v) :
    ∫ s, F (genotypes s) (traits s) ∂(sampleLaw Q N)[|genotypes ⁻¹' Γ] = m ∧ Var[fun s => F (genotypes s) (traits s); (sampleLaw Q N)[|genotypes ⁻¹' Γ]] = v := by
  have hP := conditional_probability hΓ
  have hprob := fun γ => cellsLaw_probability (N := N) hQ γ
  have em : (fun s => ∫ y, F (genotypes s) y ∂(cellsLaw Q (genotypes s))) =ᵐ[(sampleLaw Q N)[|genotypes ⁻¹' Γ]] fun _ => m := by
    filter_upwards [ae_event Γ] with s hs using hm _ hs
  have ev : (fun s => Var[F (genotypes s); cellsLaw Q (genotypes s)]) =ᵐ[(sampleLaw Q N)[|genotypes ⁻¹' Γ]] fun _ => v := by
    filter_upwards [ae_event Γ] with s hs using hv _ hs
  constructor
  · rw [(expect hQ Γ F fun γ => (hF γ).integrable one_le_two).2, integral_congr_ae em]
    simp
  · rw [(total hQ Γ hΓ F hF).2, integral_congr_ae ev, variance_congr em, variance_eq_sub (memLp_const m)]
    simp

end Sampling

end PhantomEpistasis
