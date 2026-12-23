-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace PhantomEpistasis

open Finset Matrix MeasureTheory ProbabilityTheory Filter Topology Asymptotics

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {Ω₀ : Type*} [MeasurableSpace Ω₀]

theorem finite_domain_measurable
    {T U : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T] [MeasurableSpace U] (f : T → U) :
    Measurable f := by
  intro s hs
  exact (Set.toFinite (f ⁻¹' s)).measurableSet

theorem finite_comap_le
    {T : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T] (Z : Ω₀ → T) (hZ : Measurable Z) :
    MeasurableSpace.comap Z ⊤ ≤ ‹MeasurableSpace Ω₀› := by
  intro s hs
  rcases hs with ⟨t, ht, rfl⟩
  exact hZ (Set.toFinite t).measurableSet

theorem integral_cond_eq_aux
    (P : Measure Ω₀) (B : Set Ω₀) (Y : Ω₀ → ℝ) :
    (∫ o, Y o ∂P[|B]) =
      (P.real B)⁻¹ * ∫ o in B, Y o ∂P := by
  simp [ProbabilityTheory.cond, Measure.real, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul]

theorem cond_real_eq_aux
    (P : Measure Ω₀) (B C : Set Ω₀) (hC : MeasurableSet C) :
    (P[|B]).real C = P.real (B ∩ C) / P.real B := by
  simp only [ProbabilityTheory.cond, Measure.real, Measure.smul_apply,
    Measure.restrict_apply hC, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_mul_inv]
  rw [Set.inter_comm, mul_comm]

theorem finite_state_integral_aux
    {T : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T]
    (P : Measure Ω₀) [IsFiniteMeasure P]
    (Z : Ω₀ → T) (hZ : Measurable Z) (u : T → ℝ) :
    Integrable (fun o => u (Z o)) P ∧
      (∫ o, u (Z o) ∂P) =
        ∑ t, P.real {o | Z o = t} * u t := by
  classical
  let v : T → Ω₀ → ℝ :=
    fun t => {o | Z o = t}.indicator (fun _ => u t)
  have hs (t : T) : MeasurableSet {o | Z o = t} :=
    hZ (measurableSet_singleton t)
  have hv (t : T) : Integrable (v t) P := by
    exact (integrable_const (u t)).indicator (hs t)
  have hvint (t : T) :
      (∫ o, v t o ∂P) = P.real {o | Z o = t} * u t := by
    simpa only [v, smul_eq_mul] using
      (integral_indicator_const (μ := P) (u t) (hs t))
  have hsum (s : Finset T) :
      Integrable (fun o => ∑ t ∈ s, v t o) P ∧
        (∫ o, ∑ t ∈ s, v t o ∂P) =
          ∑ t ∈ s, P.real {o | Z o = t} * u t := by
    induction s using Finset.induction_on with
    | empty =>
        simp
    | @insert t s hts ih =>
        simp only [Finset.sum_insert hts]
        refine ⟨(hv t).add ih.1, ?_⟩
        rw [integral_add (hv t) ih.1, hvint, ih.2]
  have heq :
      (fun o => ∑ t : T, v t o) = (fun o => u (Z o)) := by
    funext o
    simp [v, Set.indicator_apply]
  have h := hsum Finset.univ
  rw [heq] at h
  exact h

theorem finite_state_setIntegral_aux
    {T : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T]
    (P : Measure Ω₀) [IsFiniteMeasure P]
    (Z : Ω₀ → T) (hZ : Measurable Z)
    (a : T → Prop) [DecidablePred a] (u : T → ℝ) :
    Integrable (fun o => u (Z o)) P ∧
      (∫ o in {o | a (Z o)}, u (Z o) ∂P) =
        ∑ t, if a t then P.real {o | Z o = t} * u t else 0 := by
  classical
  have hB : MeasurableSet {o | a (Z o)} :=
    hZ (Set.toFinite {t : T | a t}).measurableSet
  have h :=
    (finite_state_integral_aux P Z hZ
      (fun t => if a t then u t else 0)).2
  have hfun :
      (fun o => if a (Z o) then u (Z o) else 0) =
        {o | a (Z o)}.indicator (fun o => u (Z o)) := by
    funext o
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [hfun, integral_indicator hB] at h
  refine ⟨(finite_state_integral_aux P Z hZ u).1, ?_⟩
  simpa only [mul_ite, mul_zero] using h

theorem finite_state_memLp_two_aux
    {T : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T]
    (P : Measure Ω₀) [IsFiniteMeasure P]
    (Z : Ω₀ → T) (hZ : Measurable Z) (u : T → ℝ) :
    MemLp (fun o => u (Z o)) 2 P := by
  apply (memLp_two_iff_integrable_sq
    ((finite_domain_measurable u).comp hZ).aestronglyMeasurable).2
  exact (finite_state_integral_aux P Z hZ (fun t => u t ^ 2)).1

/-- A zero conditional mean identifies conditional variance with the
conditional second moment. -/
theorem condExp_sq_of_condVar_aux
    {α : Type*} [m₀ : MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P]
    (ε : α → ℝ) (hε : MemLp ε 2 P) (c : ℝ)
    (m : MeasurableSpace α) (hm : m ≤ m₀)
    (hmean : P[ε | m] =ᵐ[P] 0)
    (hvar : Var[ε; P | m] =ᵐ[P] fun _ => c) :
    P[(fun o => ε o ^ 2) | m] =ᵐ[P] fun _ => c := by
  letI : MeasurableSpace α := m₀
  have hsq :
      (ε - P[ε | m]) ^ 2 =ᵐ[P] (fun o => ε o ^ 2) := by
    filter_upwards [hmean] with o ho
    have ho' : P[ε | m] o = 0 := ho
    simp only [Pi.pow_def, Pi.sub_apply, ho', sub_zero]
  have hc :
      Var[ε; P | m] =ᵐ[P] P[(fun o => ε o ^ 2) | m] := by
    exact condExp_congr_ae (m := m) hsq
  exact hc.symm.trans hvar

/-- Zero conditional residual mean removes the cross term on every state event.
A conditional residual second moment then determines the trait's second moment. -/
theorem finite_state_second_setIntegral_aux
    {α : Type*} [m₀ : MeasurableSpace α]
    {T : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T]
    (P : Measure α) [IsProbabilityMeasure P]
    (Z : α → T) (hZ : Measurable Z)
    (a : T → Prop) [DecidablePred a]
    (u : T → ℝ) (Y : α → ℝ) (hY : MemLp Y 2 P) (c : ℝ)
    (hres :
      P[(fun o => Y o - u (Z o)) |
        MeasurableSpace.comap Z ⊤] =ᵐ[P] 0)
    (hsecond :
      P[(fun o => (Y o - u (Z o)) ^ 2) |
        MeasurableSpace.comap Z ⊤] =ᵐ[P] fun _ => c) :
    (∫ o in {o | a (Z o)}, Y o ^ 2 ∂P) =
      ∫ o in {o | a (Z o)}, (u (Z o) ^ 2 + c) ∂P := by
  classical
  let m : MeasurableSpace α := MeasurableSpace.comap Z ⊤
  let B : Set α := {o | a (Z o)}
  let ε : α → ℝ := fun o => Y o - u (Z o)
  letI : MeasurableSpace α := m₀
  have hm : m ≤ m₀ := finite_comap_le Z hZ
  have ha : MeasurableSet[m] B := by
    exact ⟨{t : T | a t}, by trivial, rfl⟩
  have hZm : @Measurable α T m ‹MeasurableSpace T› Z := by
    intro s hs
    exact ⟨s, by trivial, rfl⟩
  have huMeas : StronglyMeasurable[m] (fun o => u (Z o)) := by
    letI : MeasurableSpace α := m
    exact ((finite_domain_measurable u).comp hZm).stronglyMeasurable
  have hu : MemLp (fun o => u (Z o)) 2 P :=
    finite_state_memLp_two_aux P Z hZ u
  have hε : MemLp ε 2 P := hY.sub hu
  have hres' : P[ε | m] =ᵐ[P] 0 := hres
  have hsecond' :
      P[(fun o => ε o ^ 2) | m] =ᵐ[P] fun _ => c := hsecond
  have hcross : Integrable (fun o => u (Z o) * ε o) P := by
    have hc :
        Integrable
          (fun o =>
            (1 / 4 : ℝ) *
              ((u (Z o) + ε o) ^ 2 - (u (Z o) - ε o) ^ 2)) P :=
      ((hu.add hε).integrable_sq.sub
        (hu.sub hε).integrable_sq).const_mul (1 / 4 : ℝ)
    have hid :
        (fun o => u (Z o) * ε o) =
          (fun o =>
            (1 / 4 : ℝ) *
              ((u (Z o) + ε o) ^ 2 - (u (Z o) - ε o) ^ 2)) := by
      funext o
      ring
    rw [hid]
    exact hc
  have hcross0 :
      P[(fun o => u (Z o) * ε o) | m] =ᵐ[P] 0 := by
    have hpull :=
      condExp_mul_of_stronglyMeasurable_left
        (μ := P) (m := m) huMeas hcross
        (hε.integrable one_le_two)
    filter_upwards [hpull, hres'] with o ho hzero
    simpa only [Pi.mul_def, Pi.mul_apply, Pi.zero_apply, hzero, mul_zero] using ho
  have hcrossSet :
      (∫ o in B, u (Z o) * ε o ∂P) = 0 := by
    calc
      _ = ∫ o in B, P[(fun o => u (Z o) * ε o) | m] o ∂P :=
        (setIntegral_condExp hm hcross ha).symm
      _ = ∫ _ in B, (0 : ℝ) ∂P :=
        integral_congr_ae (ae_restrict_of_ae hcross0)
      _ = 0 := by simp
  have hεSet :
      (∫ o in B, ε o ^ 2 ∂P) = ∫ _ in B, c ∂P := by
    calc
      _ = ∫ o in B, P[(fun o => ε o ^ 2) | m] o ∂P :=
        (setIntegral_condExp hm hε.integrable_sq ha).symm
      _ = ∫ _ in B, c ∂P :=
        integral_congr_ae (ae_restrict_of_ae hsecond')
  have hu2 : Integrable (fun o => u (Z o) ^ 2) P :=
    hu.integrable_sq
  have htwocross :
      Integrable (fun o => 2 * (u (Z o) * ε o)) P :=
    hcross.const_mul 2
  have hid :
      (fun o => Y o ^ 2) =
        (fun o =>
          u (Z o) ^ 2 + 2 * (u (Z o) * ε o) + ε o ^ 2) := by
    funext o
    dsimp only [ε]
    ring
  change (∫ o in B, Y o ^ 2 ∂P) =
    ∫ o in B, (u (Z o) ^ 2 + c) ∂P
  calc
    _ = (∫ o in B, u (Z o) ^ 2 ∂P) +
          2 * (∫ o in B, u (Z o) * ε o ∂P) +
          (∫ o in B, ε o ^ 2 ∂P) := by
      have houter :=
        integral_add (μ := P.restrict B)
          (hu2.add htwocross).integrableOn
          hε.integrable_sq.integrableOn
      have hinner :=
        integral_add (μ := P.restrict B)
          hu2.integrableOn htwocross.integrableOn
      simp only [Pi.add_apply] at houter hinner
      rw [hid, houter, hinner, integral_const_mul]
    _ = ∫ o in B, (u (Z o) ^ 2 + c) ∂P := by
      rw [hcrossSet, hεSet, mul_zero, add_zero]
      exact (integral_add hu2.integrableOn
        (integrable_const c).integrableOn).symm

/-- The conditioning σ-algebra need only contain the selected event.
The ambient measurable space is named explicitly to avoid instance shadowing. -/
theorem finite_state_cell_moments
    {α : Type*} [m₀ : MeasurableSpace α]
    {T : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T]
    (P : Measure α) [IsProbabilityMeasure P]
    (Z : α → T) (hZ : Measurable Z)
    (a : T → Prop) [DecidablePred a]
    (u : T → ℝ) (Y : α → ℝ) (hY : Integrable Y P)
    (m : MeasurableSpace α) (hm : m ≤ m₀)
    (ha : MeasurableSet[m] {o | a (Z o)}) :
    P.real {o | a (Z o)} =
        (∑ t, if a t then P.real {o | Z o = t} else 0) ∧
      ((P[(fun o => Y o - u (Z o)) | m] =ᵐ[P] 0) →
        (∫ o, Y o ∂P[|{o | a (Z o)}]) =
          (∑ t, if a t then P.real {o | Z o = t} * u t else 0) /
            (∑ t, if a t then P.real {o | Z o = t} else 0)) ∧
      ((P[Y | m] =ᵐ[P] fun o => u (Z o)) →
        (∫ o, Y o ∂P[|{o | a (Z o)}]) =
          (∑ t, if a t then P.real {o | Z o = t} * u t else 0) /
            (∑ t, if a t then P.real {o | Z o = t} else 0)) := by
  letI : MeasurableSpace α := m₀
  have hu := finite_state_setIntegral_aux P Z hZ a u
  have hmass :
      P.real {o | a (Z o)} =
        ∑ t, if a t then P.real {o | Z o = t} else 0 := by
    simpa [Measure.real] using
      (finite_state_setIntegral_aux P Z hZ a (fun _ => (1 : ℝ))).2
  have hfinish
      (heq :
        (∫ o in {o | a (Z o)}, Y o ∂P) =
          ∫ o in {o | a (Z o)}, u (Z o) ∂P) :
      (∫ o, Y o ∂P[|{o | a (Z o)}]) =
        (∑ t, if a t then P.real {o | Z o = t} * u t else 0) /
          (∑ t, if a t then P.real {o | Z o = t} else 0) := by
    rw [integral_cond_eq_aux, heq, hu.2, hmass, div_eq_mul_inv]
    exact mul_comm _ _
  refine ⟨hmass, ?_, ?_⟩
  · intro hres
    apply hfinish
    have hzero :
        (∫ o in {o | a (Z o)},
          P[(fun o => Y o - u (Z o)) | m] o ∂P) = 0 := by
      calc
        _ = ∫ _ in {o | a (Z o)}, (0 : ℝ) ∂P :=
          integral_congr_ae (ae_restrict_of_ae hres)
        _ = 0 := by simp
    have hset :
        (∫ o in {o | a (Z o)},
          P[(fun o => Y o - u (Z o)) | m] o ∂P) =
          ∫ o in {o | a (Z o)}, (Y o - u (Z o)) ∂P :=
      setIntegral_condExp hm (hY.sub hu.1) ha
    have hdiff :
        (∫ o in {o | a (Z o)}, Y o ∂P) -
          (∫ o in {o | a (Z o)}, u (Z o) ∂P) = 0 := by
      calc
        _ = ∫ o in {o | a (Z o)}, (Y o - u (Z o)) ∂P :=
          (integral_sub hY.integrableOn hu.1.integrableOn).symm
        _ = 0 := hset.symm.trans hzero
    exact sub_eq_zero.mp hdiff
  · intro hmean
    apply hfinish
    exact (setIntegral_condExp hm hY ha).symm.trans
      (integral_congr_ae (ae_restrict_of_ae hmean))

theorem inbredWeight_marginal_aux [DecidableEq Ω]
    (p : Hap → ℝ) (law : ChromLaw Ω p) (F : ℝ) (h h' : Hap) :
    (∑ ω, ∑ ω', inbredWeight F law.ν h ω h' ω') =
      (1 - F) * (p h * p h') + if h = h' then F * p h else 0 := by
  classical
  have hiid :
      (∑ ω, ∑ ω', (1 - F) * (law.ν h ω * law.ν h' ω')) =
        (1 - F) * (p h * p h') := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, law.marg]
  have hdiag :
      (∑ ω, ∑ ω', if h = h' ∧ ω = ω' then F * law.ν h ω else 0) =
        if h = h' then F * p h else 0 := by
    by_cases hh : h = h'
    · subst h'
      simp [← Finset.mul_sum, law.marg]
    · simp [hh]
  simp only [inbredWeight, Finset.sum_add_distrib]
  exact congrArg₂ (fun x y : ℝ => x + y) hiid hdiag

theorem inbred_mass_sum_aux [DecidableEq Ω]
    (p : Hap → ℝ) (law : ChromLaw Ω p) (F : ℝ) (g : Cell) :
    (∑ h, ∑ ω, ∑ h', ∑ ω',
      if geno h h' = g then inbredWeight F law.ν h ω h' ω' else 0) =
        inbredCellProb F p g := by
  classical
  unfold inbredCellProb
  apply Finset.sum_congr rfl
  intro h hh
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h' hh'
  by_cases hg : geno h h' = g
  · simp only [hg, ite_true]
    exact inbredWeight_marginal_aux p law F h h'
  · simp [hg]

theorem geno_pair_exists_aux (g : Cell) :
    ∃ h h' : Hap, geno h h' = g := by
  rcases g with ⟨g₁, g₂⟩
  fin_cases g₁ <;> fin_cases g₂ <;> decide

theorem inbredCellProb_pos_aux
    (p : Hap → ℝ) (hp : InteriorSimplex p)
    (F : ℝ) (hF0 : 0 ≤ F) (hF1 : F < 1) (g : Cell) :
    0 < inbredCellProb F p g := by
  classical
  let w : Hap → Hap → ℝ := fun h h' =>
    if geno h h' = g then
      (1 - F) * (p h * p h') + (if h = h' then F * p h else 0)
    else 0
  have hd (h h' : Hap) :
      0 ≤ if h = h' then F * p h else 0 := by
    split_ifs
    · exact mul_nonneg hF0 (hp.1 h).le
    · exact le_rfl
  have hn (h h' : Hap) : 0 ≤ w h h' := by
    by_cases hg : geno h h' = g
    · dsimp only [w]
      rw [ite_eq_left hg]
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr hF1.le)
          (mul_nonneg (hp.1 h).le (hp.1 h').le))
        (hd h h')
    · simp [w, hg]
  obtain ⟨h, h', hgeno⟩ := geno_pair_exists_aux g
  have ht : 0 < w h h' := by
    dsimp only [w]
    rw [ite_eq_left hgeno]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr hF1) (mul_pos (hp.1 h) (hp.1 h')))
      (hd h h')
  have hle₁ : w h h' ≤ ∑ k : Hap, w h k :=
    Finset.single_le_sum (fun k _ => hn h k) (Finset.mem_univ h')
  have hle₂ : (∑ k : Hap, w h k) ≤ ∑ j : Hap, ∑ k : Hap, w j k :=
    Finset.single_le_sum
      (fun j _ => Finset.sum_nonneg (fun k _ => hn j k))
      (Finset.mem_univ h)
  change 0 < ∑ j : Hap, ∑ k : Hap, w j k
  exact lt_of_lt_of_le ht (hle₁.trans hle₂)

/-- Theorem 2B(1): if the two chromosomes have the joint law of homogeneous Wright inbreeding with `F ∈ [0, 1)`, and `E[ε | G₁, G₂] = 0`, then
`E[Y | G = g]` is the finite sum `inbredCellMean`. -/
theorem trait_inbred_mean_proof [DecidableEq Ω] (p : Hap → ℝ) (hp : InteriorSimplex p) (law : ChromLaw Ω p) (F : ℝ) (hF0 : 0 ≤ F) (hF1 : F < 1) (P : Measure Ω₀)
    [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω) (hX : Measurable X) (hX' : Measurable X')
    (hlaw : ∀ h ω h' ω', P.real {o | X o = (h, ω) ∧ X' o = (h', ω')} = inbredWeight F law.ν h ω h' ω') (y : Hap → Ω → Hap → Ω → ℝ) (Y : Ω₀ → ℝ)
    (hY : Integrable Y P) (hres : P[residual y X X' Y | genoInfo X X'] =ᵐ[P] 0) (g : Cell) :
    P.real {o | genoOf X X' o = g} = inbredCellProb F p g ∧ 0 < inbredCellProb F p g ∧
      ∫ o, Y o ∂P[|{o | genoOf X X' o = g}] = inbredCellMean F law.ν y g := by
  classical
  let Z : Ω₀ → (Hap × Ω) × (Hap × Ω) := fun o => (X o, X' o)
  let a : ((Hap × Ω) × (Hap × Ω)) → Prop :=
    fun t => geno t.1.1 t.2.1 = g
  let u : ((Hap × Ω) × (Hap × Ω)) → ℝ :=
    fun t => y t.1.1 t.1.2 t.2.1 t.2.2
  have hZ : Measurable Z := by
    dsimp only [Z]
    fun_prop
  have hgeno : Measurable (genoOf X X') := by
    exact
      (finite_domain_measurable
        (fun t : (Hap × Ω) × (Hap × Ω) => geno t.1.1 t.2.1)).comp hZ
  have hm : genoInfo X X' ≤ ‹MeasurableSpace Ω₀› :=
    finite_comap_le (genoOf X X') hgeno
  have ha : MeasurableSet[genoInfo X X'] {o | a (Z o)} := by
    exact ⟨{g}, by trivial, rfl⟩
  have hz :=
    finite_state_cell_moments P Z hZ a u Y hY (genoInfo X X') hm ha
  have hsum :
      (∑ t : (Hap × Ω) × (Hap × Ω),
        if a t then P.real {o | Z o = t} else 0) =
          inbredCellProb F p g := by
    calc
      _ = (∑ h, ∑ ω, ∑ h', ∑ ω',
          if geno h h' = g then inbredWeight F law.ν h ω h' ω' else 0) := by
        simp only [a, Z, Fintype.sum_prod_type, Prod.mk.injEq, hlaw]
      _ = inbredCellProb F p g := inbred_mass_sum_aux p law F g
  refine ⟨hz.1.trans hsum, inbredCellProb_pos_aux p hp F hF0 hF1 g, ?_⟩
  have hres' :
      P[(fun o => Y o - u (Z o)) | genoInfo X X'] =ᵐ[P] 0 := hres
  simpa only [a, Z, u, genoOf, inbredCellMean, Fintype.sum_prod_type,
    Prod.mk.injEq, hlaw] using (hz.2.1 hres')

/-- Theorem 2B(1), scope note: under inbreeding and eq. (exog), `Var(Y | G = g)` is the finite sum `inbredCellVar`. -/
theorem trait_inbred_variance_proof [DecidableEq Ω] (p : Hap → ℝ) (hp : InteriorSimplex p) (law : ChromLaw Ω p) (F : ℝ) (hF0 : 0 ≤ F) (hF1 : F < 1)
    (P : Measure Ω₀) [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω) (hX : Measurable X) (hX' : Measurable X')
    (hlaw : ∀ h ω h' ω', P.real {o | X o = (h, ω) ∧ X' o = (h', ω')} = inbredWeight F law.ν h ω h' ω') (y : Hap → Ω → Hap → Ω → ℝ) (Y : Ω₀ → ℝ)
    (hY : MemLp Y 2 P) (σε2 : ℝ) (hres : P[residual y X X' Y | stateInfo X X'] =ᵐ[P] 0)
    (hvar : Var[residual y X X' Y; P | stateInfo X X'] =ᵐ[P] fun _ => σε2) (g : Cell) :
    Var[Y; P[|{o | genoOf X X' o = g}]] = inbredCellVar F law.ν y σε2 g := by
  classical
  let Z : Ω₀ → (Hap × Ω) × (Hap × Ω) := fun o => (X o, X' o)
  let a : ((Hap × Ω) × (Hap × Ω)) → Prop :=
    fun t => geno t.1.1 t.2.1 = g
  let u : ((Hap × Ω) × (Hap × Ω)) → ℝ :=
    fun t => y t.1.1 t.1.2 t.2.1 t.2.2
  let B : Set Ω₀ := {o | a (Z o)}
  have hZ : Measurable Z := by
    dsimp only [Z]
    fun_prop
  have hm : stateInfo X X' ≤ ‹MeasurableSpace Ω₀› :=
    finite_comap_le Z hZ
  have ha : MeasurableSet[stateInfo X X'] {o | a (Z o)} := by
    exact ⟨{t | a t}, by trivial, rfl⟩
  have hYint : Integrable Y P := hY.integrable one_le_two
  have hz :=
    finite_state_cell_moments P Z hZ a u Y hYint
      (stateInfo X X') hm ha
  have hsum :
      (∑ t : (Hap × Ω) × (Hap × Ω),
        if a t then P.real {o | Z o = t} else 0) =
          inbredCellProb F p g := by
    calc
      _ = (∑ h, ∑ ω, ∑ h', ∑ ω',
          if geno h h' = g then inbredWeight F law.ν h ω h' ω' else 0) := by
        simp only [a, Z, Fintype.sum_prod_type, Prod.mk.injEq, hlaw]
      _ = inbredCellProb F p g := inbred_mass_sum_aux p law F g
  have hmass : P.real B = inbredCellProb F p g :=
    hz.1.trans hsum
  have hpos : 0 < P.real B := by
    rw [hmass]
    exact inbredCellProb_pos_aux p hp F hF0 hF1 g
  have hB0 : P B ≠ 0 := by
    intro hzero
    have hr : P.real B = 0 := by
      simp [Measure.real, hzero]
    exact (ne_of_gt hpos) hr
  letI : IsProbabilityMeasure (P[|B]) :=
    cond_isProbabilityMeasure hB0
  have hYcond : MemLp Y 2 (P[|B]) := by
    change MemLp Y 2 ((P B)⁻¹ • P.restrict B)
    exact (hY.restrict B).smul_measure (by simp [hB0])
  have hres' :
      P[(fun o => Y o - u (Z o)) | stateInfo X X'] =ᵐ[P] 0 := hres
  have hε : MemLp (residual y X X' Y) 2 P := by
    exact hY.sub (finite_state_memLp_two_aux P Z hZ u)
  have hresSq :
      P[(fun o => (Y o - u (Z o)) ^ 2) |
        stateInfo X X'] =ᵐ[P] fun _ => σε2 :=
    condExp_sq_of_condVar_aux P (residual y X X' Y) hε σε2
      (stateInfo X X') hm hres hvar
  have hsetSecond :=
    finite_state_second_setIntegral_aux P Z hZ a u Y hY σε2
      hres' hresSq
  have hstateSecond :=
    finite_state_setIntegral_aux P Z hZ a
      (fun t => u t ^ 2 + σε2)
  have hmeanCond := hz.2.1 hres'
  have hsecondCond :
      (∫ o, Y o ^ 2 ∂P[|{o | a (Z o)}]) =
        (∑ t, if a t then
          P.real {o | Z o = t} * (u t ^ 2 + σε2) else 0) /
          (∑ t, if a t then P.real {o | Z o = t} else 0) := by
    rw [integral_cond_eq_aux, hsetSecond, hstateSecond.2,
      hz.1, div_eq_mul_inv]
    exact mul_comm _ _
  have hv :
      Var[Y; P[|{o | a (Z o)}]] =
        (∑ t, if a t then
          P.real {o | Z o = t} * (u t ^ 2 + σε2) else 0) /
          (∑ t, if a t then P.real {o | Z o = t} else 0) -
        ((∑ t, if a t then
          P.real {o | Z o = t} * u t else 0) /
          (∑ t, if a t then P.real {o | Z o = t} else 0)) ^ 2 := by
    calc
      _ = (∫ o, Y o ^ 2 ∂P[|B]) -
            (∫ o, Y o ∂P[|B]) ^ 2 :=
        variance_eq_sub hYcond
      _ = _ := by
        rw [hsecondCond, hmeanCond]
  simpa only [a, Z, u, genoOf, inbredCellVar, inbredCellMean,
    Fintype.sum_prod_type, Prod.mk.injEq, hlaw] using hv

/-- Theorem 2B(2): an individual has a subpopulation label `L` with weights `π_s`, haplotypes `H`, `H'` that are independent draws from `p⁽ˢ⁾` given `L = s`, and a
trait with `E[Y | L, G₁, G₂] = μ₀⁽ᴸ⁾`. Then `P(L = s | G = g)` is the posterior weight `mixPost`, and `E[Y | G = g]` is the finite sum `mixCellMean`. -/
theorem trait_mixture_mean_proof {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] (π : S → ℝ) (ps : S → Hap → ℝ) (m0 : S → ℝ)
    (_hπ : ∀ s, 0 < π s) (_hπ1 : ∑ s, π s = 1) (_hps : ∀ s, Simplex (ps s)) (hP : ∀ g, 0 < ∑ s, π s * cellProb (ps s) g) (P : Measure Ω₀) [IsProbabilityMeasure P] (L : Ω₀ → S) (H H' : Ω₀ → Hap) (hL : Measurable L)
    (hH : Measurable H) (hH' : Measurable H') (hlaw : ∀ s h h', P.real {o | L o = s ∧ H o = h ∧ H' o = h'} = π s * (ps s h * ps s h')) (Y : Ω₀ → ℝ)
    (hY : Integrable Y P) (hmean : P[Y | MeasurableSpace.comap (fun o => (L o, geno (H o) (H' o))) ⊤] =ᵐ[P] fun o => m0 (L o)) (g : Cell) :
    (∀ s, (P[|{o | geno (H o) (H' o) = g}]).real {o | L o = s} = mixPost π ps g s) ∧
      ∫ o, Y o ∂P[|{o | geno (H o) (H' o) = g}] = mixCellMean π ps m0 g := by
  classical
  let Z : Ω₀ → S × (Hap × Hap) := fun o => (L o, (H o, H' o))
  let R : Ω₀ → S × Cell := fun o => (L o, geno (H o) (H' o))
  let a : S × (Hap × Hap) → Prop := fun t => geno t.2.1 t.2.2 = g
  let u : S × (Hap × Hap) → ℝ := fun t => m0 t.1
  let B : Set Ω₀ := {o | geno (H o) (H' o) = g}
  have hZ : Measurable Z := by
    dsimp only [Z]
    fun_prop
  have hR : Measurable R := by
    exact
      (finite_domain_measurable
        (fun t : S × (Hap × Hap) => (t.1, geno t.2.1 t.2.2))).comp hZ
  have hm : MeasurableSpace.comap R ⊤ ≤ ‹MeasurableSpace Ω₀› :=
    finite_comap_le R hR
  have ha : MeasurableSet[MeasurableSpace.comap R ⊤] {o | a (Z o)} := by
    exact ⟨{t : S × Cell | t.2 = g}, by trivial, rfl⟩
  have hz :=
    finite_state_cell_moments P Z hZ a u Y hY
      (MeasurableSpace.comap R ⊤) hm ha
  have hden :
      (∑ t : S × (Hap × Hap),
        if a t then P.real {o | Z o = t} else 0) =
          ∑ s, π s * cellProb (ps s) g := by
    simp only [a, Z, cellProb, Fintype.sum_prod_type, Prod.mk.injEq,
      hlaw, Finset.mul_sum, mul_ite, mul_zero]
  have hnum :
      (∑ t : S × (Hap × Hap),
        if a t then P.real {o | Z o = t} * u t else 0) =
          ∑ s, π s * cellProb (ps s) g * m0 s := by
    simp only [a, Z, u, cellProb, Fintype.sum_prod_type, Prod.mk.injEq,
      hlaw, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul,
      mul_zero, zero_mul]
  have hmass : P.real B = ∑ s, π s * cellProb (ps s) g :=
    hz.1.trans hden
  have hmass_s (s : S) :
      P.real {o | L o = s ∧ geno (H o) (H' o) = g} =
        π s * cellProb (ps s) g := by
    have has :
        MeasurableSet[MeasurableSpace.comap R ⊤]
          {o | (Z o).1 = s ∧ geno (Z o).2.1 (Z o).2.2 = g} := by
      exact ⟨{t : S × Cell | t.1 = s ∧ t.2 = g}, by trivial, rfl⟩
    have hsInfo :=
      finite_state_cell_moments P Z hZ
        (fun t : S × (Hap × Hap) => t.1 = s ∧ geno t.2.1 t.2.2 = g)
        u Y hY (MeasurableSpace.comap R ⊤) hm has
    have hsMass := hsInfo.1
    simpa [Z, cellProb, Fintype.sum_prod_type, Prod.mk.injEq, hlaw,
      ite_and, Finset.sum_ite_irrel, Finset.mul_sum, mul_ite, mul_add] using hsMass
  constructor
  · intro s
    have hinter :
        B ∩ {o | L o = s} =
          {o | L o = s ∧ geno (H o) (H' o) = g} := by
      ext o
      exact and_comm
    calc
      (P[|B]).real {o | L o = s} =
          P.real (B ∩ {o | L o = s}) / P.real B :=
        cond_real_eq_aux P B {o | L o = s}
          (hL (measurableSet_singleton s))
      _ = (π s * cellProb (ps s) g) /
          (∑ s, π s * cellProb (ps s) g) := by
        rw [hinter, hmass_s, hmass]
      _ = mixPost π ps g s := rfl
  · have hmean' :
        P[Y | MeasurableSpace.comap R ⊤] =ᵐ[P] fun o => u (Z o) := hmean
    have h := hz.2.2 hmean'
    rw [hnum, hden] at h
    exact h

end PhantomEpistasis
