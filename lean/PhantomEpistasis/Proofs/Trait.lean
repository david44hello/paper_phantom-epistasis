-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.TraitMixtures
public import PhantomEpistasis.Proofs.Projection
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The conditional moments of a trait are the finite sums of the model -/

@[expose] public section

namespace PhantomEpistasis

open Finset Matrix MeasureTheory ProbabilityTheory Filter Topology Asymptotics

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {Ω₀ : Type*} [MeasurableSpace Ω₀]

namespace Trait

section General

variable {P : Measure Ω₀} [IsProbabilityMeasure P] {ν : Hap → Ω → ℝ} {X X' : Ω₀ → Hap × Ω}

omit [Fintype Ω] [IsProbabilityMeasure P] in
theorem joint (hX : TwoChromosomes P ν X X') (h : Hap) (ω : Ω) (h' : Hap) (ω' : Ω) : P.real {o | X o = (h, ω) ∧ X' o = (h', ω')} = ν h ω * ν h' ω' := by
  have h1 := (indepFun_iff_measure_inter_preimage_eq_mul.mp hX.indep) {(h, ω)} {(h', ω')} (measurableSet_singleton _) (measurableSet_singleton _)
  rw [← hX.law_fst, ← hX.law_snd, measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal h1

omit [Fintype Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
theorem states_measurable (hX : TwoChromosomes P ν X X') : Measurable fun o => (X o, X' o) := hX.measurable_fst.prodMk hX.measurable_snd

/-- Probability and conditional mean of an event of the two haplotypes that belongs to the information `m`. -/
theorem event_mean {α : Type*} (m : MeasurableSpace α) [m₀ : MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {X X' : α → Hap × Ω}
    (hX : TwoChromosomes P ν X X') (y : Hap → Ω → Hap → Ω → ℝ) (Y : α → ℝ) (hY : Integrable Y P) (E : Hap → Hap → Prop) [DecidableRel E] (hm : m ≤ m₀) (ha : MeasurableSet[m] {o | E (X o).1 (X' o).1}) (hres : P[residual y X X' Y | m] =ᵐ[P] 0) :
    P.real {o | E (X o).1 (X' o).1} = probEv ν E ∧ ∫ o, Y o ∂P[|{o | E (X o).1 (X' o).1}] = condExp ν E y := by
  have h := finite_state_cell_moments P (fun o => (X o, X' o)) (states_measurable hX) (fun t => E t.1.1 t.2.1) (fun t => y t.1.1 t.1.2 t.2.1 t.2.2) Y hY m hm ha
  constructor
  · simpa only [probEv, Fintype.sum_prod_type, Prod.mk.injEq, joint hX] using h.1
  · simpa only [PhantomEpistasis.condExp, probEv, Fintype.sum_prod_type, Prod.mk.injEq, joint hX] using h.2.1 hres

theorem state_event (hX : TwoChromosomes P ν X X') (E : Hap → Hap → Prop) :
    stateInfo X X' ≤ ‹MeasurableSpace Ω₀› ∧ MeasurableSet[stateInfo X X'] {o | E (X o).1 (X' o).1} :=
  ⟨finite_comap_le _ (states_measurable hX), ⟨{t | E t.1.1 t.2.1}, trivial, rfl⟩⟩

theorem event_variance (hX : TwoChromosomes P ν X X') (y : Hap → Ω → Hap → Ω → ℝ) (Y : Ω₀ → ℝ) (hY : MemLp Y 2 P) (σε2 : ℝ)
    (hres : P[residual y X X' Y | stateInfo X X'] =ᵐ[P] 0) (hvar : Var[residual y X X' Y; P | stateInfo X X'] =ᵐ[P] fun _ => σε2)
    (E : Hap → Hap → Prop) [DecidableRel E] (hE : 0 < probEv ν E) : Var[Y; P[|{o | E (X o).1 (X' o).1}]] = condVar ν E y σε2 := by
  classical
  let Z : Ω₀ → (Hap × Ω) × (Hap × Ω) := fun o => (X o, X' o)
  let a : ((Hap × Ω) × (Hap × Ω)) → Prop := fun t => E t.1.1 t.2.1
  let u : ((Hap × Ω) × (Hap × Ω)) → ℝ := fun t => y t.1.1 t.1.2 t.2.1 t.2.2
  let B : Set Ω₀ := {o | a (Z o)}
  have hZ : Measurable Z := states_measurable hX
  obtain ⟨hm, ha⟩ := state_event hX E
  obtain ⟨hmass, hmean⟩ := event_mean _ hX y Y (hY.integrable one_le_two) E hm ha hres
  have hB0 : P B ≠ 0 := by
    intro hzero
    have hr : P.real B = 0 := by simp [Measure.real, hzero]
    have hr' : P.real B = probEv ν E := hmass
    exact hE.ne' (hr'.symm.trans hr)
  have hprob : IsProbabilityMeasure (P[|B]) := cond_isProbabilityMeasure hB0
  have hYcond : MemLp Y 2 (P[|B]) := (hY.restrict B).smul_measure (by simp [hB0])
  have hε : MemLp (residual y X X' Y) 2 P := hY.sub (finite_state_memLp_two_aux P Z hZ u)
  have hsq : P[(fun o => (Y o - u (Z o)) ^ 2) | stateInfo X X'] =ᵐ[P] fun _ => σε2 := condExp_sq_of_condVar_aux P (residual y X X' Y) hε σε2 _ hm hres hvar
  have h2 := finite_state_second_setIntegral_aux P Z hZ a u Y hY σε2 hres hsq
  have h3 := (finite_state_setIntegral_aux P Z hZ a fun t => u t ^ 2 + σε2).2
  have h4 : ∫ o, Y o ^ 2 ∂P[|B] = condExp ν E fun h ω h' ω' => y h ω h' ω' ^ 2 + σε2 := by
    rw [integral_cond_eq_aux, h2, h3, show P.real B = probEv ν E from hmass, PhantomEpistasis.condExp, div_eq_inv_mul]
    simp only [a, Z, u, Fintype.sum_prod_type, Prod.mk.injEq, joint hX]
  have h5 : Var[Y; P[|B]] = ∫ o, Y o ^ 2 ∂P[|B] - (∫ o, Y o ∂P[|B]) ^ 2 := variance_eq_sub hYcond
  change Var[Y; P[|B]] = _
  rw [h5, h4, show ∫ o, Y o ∂P[|B] = condExp ν E y from hmean]
  rfl

end General

/-! ## Probabilities of haplotype events -/

variable {p : Hap → ℝ}

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem probEv_haps (law : ChromLaw Ω p) (E : Hap → Hap → Prop) [DecidableRel E] : probEv law.ν E = ∑ h, ∑ h', if E h h' then p h * p h' else 0 := by
  unfold probEv
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h' _ => ?_
  by_cases hE : E h h'
  · simp only [ite_eq_left hE, ← mul_sum, ← sum_mul, law.marg]
  · simp [hE]

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem probEv_pos (hp : InteriorSimplex p) (law : ChromLaw Ω p) (E : Hap → Hap → Prop) [DecidableRel E] {h h' : Hap} (hE : E h h') : 0 < probEv law.ν E := by
  rw [probEv_haps]
  have nn (a b : Hap) : 0 ≤ if E a b then p a * p b else 0 := ite_nonneg (mul_pos (hp.1 a) (hp.1 b)).le le_rfl
  have h1 : (if E h h' then p h * p h' else 0) ≤ ∑ b, if E h b then p h * p b else 0 := single_le_sum (fun b _ => nn h b) (mem_univ h')
  have h2 : (∑ b, if E h b then p h * p b else 0) ≤ ∑ a, ∑ b, if E a b then p a * p b else 0 :=
    single_le_sum (f := fun a => ∑ b, if E a b then p a * p b else 0) (fun a _ => sum_nonneg fun b _ => nn a b) (mem_univ h)
  rw [ite_eq_left hE] at h1
  exact (mul_pos (hp.1 h) (hp.1 h')).trans_le (h1.trans h2)

/-! ## The called phase -/

theorem double_het (h h' : Hap) : geno h h' = (1, 1) ↔ IsCis h h' ∨ IsTrans h h' := by
  revert h h'
  decide

theorem not_both (h h' : Hap) (h1 : IsCis h h') : ¬IsTrans h h' := by
  revert h h'
  decide

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem called_sums (ν : Hap → Ω → ℝ) (y : Hap → Ω → Hap → Ω → ℝ) (psw : ℝ) (z : Bool) :
    (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = (1, 1) then ν h ω * ν h' ω' * switchKernel psw (decide (IsCis h h')) z * y h ω h' ω' else 0) =
      switchKernel psw true z * (∑ h, ∑ ω, ∑ h', ∑ ω', if IsCis h h' then ν h ω * ν h' ω' * y h ω h' ω' else 0) +
        switchKernel psw false z * ∑ h, ∑ ω, ∑ h', ∑ ω', if IsTrans h h' then ν h ω * ν h' ω' * y h ω h' ω' else 0 := by
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun h _ => sum_congr rfl fun ω _ => sum_congr rfl fun h' _ => sum_congr rfl fun ω' _ => ?_
  by_cases hc : IsCis h h'
  · have ht := not_both h h' hc
    rw [ite_eq_left ((double_het h h').mpr (Or.inl hc)), ite_eq_left hc, ite_eq_right ht, decide_eq_true hc]
    ring
  · by_cases ht : IsTrans h h'
    · rw [ite_eq_left ((double_het h h').mpr (Or.inr ht)), ite_eq_right hc, ite_eq_left ht, decide_eq_false hc]
      ring
    · rw [ite_eq_right (fun h0 => ((double_het h h').mp h0).elim hc ht), ite_eq_right hc, ite_eq_right ht]
      ring

/-- Under independence given an event `B`, the integral over `B` and a value of the label factorizes. -/
theorem label_integral (P : Measure Ω₀) [IsProbabilityMeasure P] (B : Set Ω₀) (hB0 : P B ≠ 0) (Zhat : Ω₀ → Bool) (hZ : Measurable Zhat) (Y : Ω₀ → ℝ)
    (hY : Integrable Y P) (hind : IndepFun Zhat Y P[|B]) (z : Bool) :
    ∫ o in B ∩ {o | Zhat o = z}, Y o ∂P = P.real B * ((P[|B]).real {o | Zhat o = z} * ∫ o, Y o ∂P[|B]) := by
  have hC : MeasurableSet {o | Zhat o = z} := hZ (measurableSet_singleton z)
  have hr : P.real B ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top P B)).mpr hB0
  have hYc : AEStronglyMeasurable Y (P[|B]) := hY.aestronglyMeasurable.restrict.smul_measure _
  have hφ : Measurable fun b : Bool => if b = z then (1 : ℝ) else 0 := measurable_of_countable _
  have h1 := (hind.comp hφ measurable_id).integral_fun_mul_eq_mul_integral ((hφ.comp hZ).aestronglyMeasurable) hYc
  have h2 : ∫ o, ((fun b : Bool => if b = z then (1 : ℝ) else 0) ∘ Zhat) o ∂P[|B] = (P[|B]).real {o | Zhat o = z} := by
    rw [← integral_indicator_one hC]
    refine integral_congr_ae (Eventually.of_forall fun o => ?_)
    simp [Set.indicator_apply]
  have h3 : ∫ o in B ∩ {o | Zhat o = z}, Y o ∂P = ∫ o in B, {o | Zhat o = z}.indicator Y o ∂P := (setIntegral_indicator hC).symm
  have h4 : {o | Zhat o = z}.indicator Y = fun o => ((fun b : Bool => if b = z then (1 : ℝ) else 0) ∘ Zhat) o * (id ∘ Y) o := by
    funext o
    simp [Set.indicator_apply]
  have h5 := integral_cond_eq_aux P B ({o | Zhat o = z}.indicator Y)
  rw [h3, ← h2]
  change _ = P.real B * (_ * ∫ o, (id ∘ Y) o ∂P[|B])
  rw [← h1, ← h4, h5, mul_inv_cancel_left₀ hr]

theorem label_probability (Q : Measure Ω₀) [IsProbabilityMeasure Q] (Zhat : Ω₀ → Bool) (hZ : Measurable Zhat) (b : Bool) :
    Q.real {o | Zhat o = !b} = 1 - Q.real {o | Zhat o = b} := by
  have h := probReal_compl_eq_one_sub (μ := Q) (hZ (measurableSet_singleton b))
  have e : {o | Zhat o = !b} = (Zhat ⁻¹' {b})ᶜ := by
    ext o
    cases b <;> cases h : Zhat o <;> simp [h]
  rw [e]
  exact h

end Trait

open Trait

theorem trait_model_exists_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (law : ChromLaw Ω p) :
    ∃ P : Measure ((Hap × Ω) × (Hap × Ω)), IsProbabilityMeasure P ∧ TwoChromosomes P law.ν Prod.fst Prod.snd := by
  have hsum : ∑ x : Hap × Ω, ENNReal.ofReal (law.ν x.1 x.2) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => law.nonneg x.1 x.2, Fintype.sum_prod_type]
    simp only [law.marg, hp.2, ENNReal.ofReal_one]
  let μ : Measure (Hap × Ω) := (PMF.ofFintype (fun x : Hap × Ω => ENNReal.ofReal (law.ν x.1 x.2)) hsum).toMeasure
  have hμ : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  have hat (h : Hap) (ω : Ω) : μ {(h, ω)} = ENNReal.ofReal (law.ν h ω) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rfl
  refine ⟨μ.prod μ, inferInstance, measurable_fst, measurable_snd, indepFun_prod (X := id) (Y := id) measurable_id measurable_id, fun h ω => ?_, fun h ω => ?_⟩
  · have e : {o : (Hap × Ω) × (Hap × Ω) | o.1 = (h, ω)} = {(h, ω)} ×ˢ Set.univ := by ext o; simp
    rw [e, measureReal_def, Measure.prod_prod, measure_univ, mul_one, hat, ENNReal.toReal_ofReal (law.nonneg h ω)]
  · have e : {o : (Hap × Ω) × (Hap × Ω) | o.2 = (h, ω)} = Set.univ ×ˢ {(h, ω)} := by ext o; simp
    rw [e, measureReal_def, Measure.prod_prod, measure_univ, one_mul, hat, ENNReal.toReal_ofReal (law.nonneg h ω)]

theorem trait_cell_mean_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (law : ChromLaw Ω p) (P : Measure Ω₀) [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω)
    (hX : TwoChromosomes P law.ν X X') (y : Hap → Ω → Hap → Ω → ℝ) (Y : Ω₀ → ℝ) (hY : Integrable Y P)
    (hres : P[residual y X X' Y | genoInfo X X'] =ᵐ[P] 0) (g : Cell) :
    P.real {o | genoOf X X' o = g} = cellProb p g ∧ 0 < cellProb p g ∧ ∫ o, Y o ∂P[|{o | genoOf X X' o = g}] = cellMean law.ν y g := by
  have hgeno : Measurable (genoOf X X') := (finite_domain_measurable fun t : (Hap × Ω) × (Hap × Ω) => geno t.1.1 t.2.1).comp (states_measurable hX)
  have h := event_mean (genoInfo X X') hX y Y hY (fun h h' => geno h h' = g) (finite_comap_le _ hgeno) ⟨{g}, trivial, rfl⟩ hres
  exact ⟨h.1.trans (probEv_haps law _), cell_mass_pos hp g, h.2⟩

theorem trait_event_mean_proof (p : Hap → ℝ) (law : ChromLaw Ω p) (P : Measure Ω₀) [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω)
    (hX : TwoChromosomes P law.ν X X') (y : Hap → Ω → Hap → Ω → ℝ) (Y : Ω₀ → ℝ) (hY : Integrable Y P)
    (hres : P[residual y X X' Y | stateInfo X X'] =ᵐ[P] 0) (E : Hap → Hap → Prop) [DecidableRel E] (_hE : 0 < probEv law.ν E) :
    P.real {o | E (X o).1 (X' o).1} = probEv law.ν E ∧ ∫ o, Y o ∂P[|{o | E (X o).1 (X' o).1}] = condExp law.ν E y :=
  event_mean _ hX y Y hY E (state_event hX E).1 (state_event hX E).2 hres

theorem trait_moments_proof (p : Hap → ℝ) (law : ChromLaw Ω p) (P : Measure Ω₀) [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω)
    (hX : TwoChromosomes P law.ν X X') (y : Hap → Ω → Hap → Ω → ℝ) (Y : Ω₀ → ℝ) (hY : MemLp Y 2 P) (σε2 : ℝ)
    (hres : P[residual y X X' Y | stateInfo X X'] =ᵐ[P] 0) (hvar : Var[residual y X X' Y; P | stateInfo X X'] =ᵐ[P] fun _ => σε2)
    (E : Hap → Hap → Prop) [DecidableRel E] (hE : 0 < probEv law.ν E) :
    P.real {o | E (X o).1 (X' o).1} = probEv law.ν E ∧ ∫ o, Y o ∂P[|{o | E (X o).1 (X' o).1}] = condExp law.ν E y ∧
      Var[Y; P[|{o | E (X o).1 (X' o).1}]] = condVar law.ν E y σε2 := by
  obtain ⟨h1, h2⟩ := event_mean _ hX y Y (hY.integrable one_le_two) E (state_event hX E).1 (state_event hX E).2 hres
  exact ⟨h1, h2, event_variance hX y Y hY σε2 hres hvar E hE⟩

theorem trait_cell_variance_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (law : ChromLaw Ω p) (P : Measure Ω₀) [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω)
    (hX : TwoChromosomes P law.ν X X') (y : Hap → Ω → Hap → Ω → ℝ) (Y : Ω₀ → ℝ) (hY : MemLp Y 2 P) (σε2 : ℝ)
    (hres : P[residual y X X' Y | stateInfo X X'] =ᵐ[P] 0) (hvar : Var[residual y X X' Y; P | stateInfo X X'] =ᵐ[P] fun _ => σε2) (g : Cell) :
    Var[Y; P[|{o | genoOf X X' o = g}]] = cellVar law.ν y σε2 g :=
  event_variance hX y Y hY σε2 hres hvar (fun h h' => geno h h' = g) (by
    rw [probEv_haps]
    exact cell_mass_pos hp g)

theorem trait_called_mean_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (law : ChromLaw Ω p) (P : Measure Ω₀) [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω)
    (hX : TwoChromosomes P law.ν X X') (y : Hap → Ω → Hap → Ω → ℝ) (Y : Ω₀ → ℝ) (hY : Integrable Y P)
    (hres : P[residual y X X' Y | stateInfo X X'] =ᵐ[P] 0) (Zhat : Ω₀ → Bool) (hZ : Measurable Zhat) (psw : ℝ) (_hpsw0 : 0 ≤ psw) (_hpsw1 : psw < 1 / 2)
    (hcis : IndepFun Zhat Y P[|{o | IsCis (X o).1 (X' o).1}]) (htrans : IndepFun Zhat Y P[|{o | IsTrans (X o).1 (X' o).1}])
    (ecis : (P[|{o | IsCis (X o).1 (X' o).1}]).real {o | Zhat o = false} = psw)
    (etrans : (P[|{o | IsTrans (X o).1 (X' o).1}]).real {o | Zhat o = true} = psw) (z : Bool) :
    ∫ o, Y o ∂P[|{o | genoOf X X' o = (1, 1) ∧ Zhat o = z}] = calledMean law.ν y psw z := by
  have pc : 0 < probEv law.ν IsCis := probEv_pos hp law IsCis (h := (0, 0)) (h' := (1, 1)) (Or.inl ⟨rfl, rfl⟩)
  have pt : 0 < probEv law.ν IsTrans := probEv_pos hp law IsTrans (h := (0, 1)) (h' := (1, 0)) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨c1, c2⟩ := event_mean _ hX y Y hY IsCis (state_event hX IsCis).1 (state_event hX IsCis).2 hres
  obtain ⟨t1, t2⟩ := event_mean _ hX y Y hY IsTrans (state_event hX IsTrans).1 (state_event hX IsTrans).2 hres
  have mc : MeasurableSet {o | IsCis (X o).1 (X' o).1} := (state_event hX IsCis).1 _ (state_event hX IsCis).2
  have mt : MeasurableSet {o | IsTrans (X o).1 (X' o).1} := (state_event hX IsTrans).1 _ (state_event hX IsTrans).2
  generalize hBc : {o | IsCis (X o).1 (X' o).1} = Bc at *
  generalize hBt : {o | IsTrans (X o).1 (X' o).1} = Bt at *
  have c0 : P Bc ≠ 0 := fun h => pc.ne' (by rw [← c1, measureReal_def, h, ENNReal.toReal_zero])
  have t0 : P Bt ≠ 0 := fun h => pt.ne' (by rw [← t1, measureReal_def, h, ENNReal.toReal_zero])
  have hPc : IsProbabilityMeasure P[|Bc] := cond_isProbabilityMeasure c0
  have hPt : IsProbabilityMeasure P[|Bt] := cond_isProbabilityMeasure t0
  have hC : MeasurableSet {o | Zhat o = z} := hZ (measurableSet_singleton z)
  have kc : (P[|Bc]).real {o | Zhat o = z} = switchKernel psw true z := by
    cases z
    · simpa [switchKernel] using ecis
    · have h := label_probability P[|Bc] Zhat hZ false
      rw [ecis] at h
      simpa [switchKernel] using h
  have kt : (P[|Bt]).real {o | Zhat o = z} = switchKernel psw false z := by
    cases z
    · have h := label_probability P[|Bt] Zhat hZ true
      rw [etrans] at h
      simpa [switchKernel] using h
    · simpa [switchKernel] using etrans
  have hA : {o | genoOf X X' o = (1, 1) ∧ Zhat o = z} = (Bc ∩ {o | Zhat o = z}) ∪ (Bt ∩ {o | Zhat o = z}) := by
    rw [← Set.union_inter_distrib_right, ← hBc, ← hBt]
    ext o
    exact and_congr_left' (double_het _ _)
  have hdis : Disjoint (Bc ∩ {o | Zhat o = z}) (Bt ∩ {o | Zhat o = z}) := by
    rw [← hBc, ← hBt]
    exact Set.disjoint_left.mpr fun o h1 h2 => not_both _ _ h1.1 h2.1
  have mass (B : Set Ω₀) (hB0 : P B ≠ 0) : P.real (B ∩ {o | Zhat o = z}) = P.real B * (P[|B]).real {o | Zhat o = z} := by
    rw [cond_real_eq_aux P B _ hC, mul_div_cancel₀ _ ((measureReal_ne_zero_iff (measure_ne_top P B)).mpr hB0)]
  have num (E : Hap → Hap → Prop) [DecidableRel E] (hE : 0 < probEv law.ν E) :
      probEv law.ν E * condExp law.ν E y = ∑ h, ∑ ω, ∑ h', ∑ ω', if E h h' then law.ν h ω * law.ν h' ω' * y h ω h' ω' else 0 :=
    mul_div_cancel₀ _ hE.ne'
  rw [integral_cond_eq_aux, hA, setIntegral_union hdis (mt.inter hC) hY.integrableOn hY.integrableOn, measureReal_union hdis (mt.inter hC), mass Bc c0, mass Bt t0,
    label_integral P Bc c0 Zhat hZ Y hY hcis, label_integral P Bt t0 Zhat hZ Y hY htrans, kc, kt, c1, c2, t1, t2, calledMean, called_sums, ← num IsCis pc, ← num IsTrans pt]
  have hden := called_sums law.ν (fun _ _ _ _ => 1) psw z
  simp only [mul_one] at hden
  rw [hden, div_eq_inv_mul]
  change _ = (switchKernel psw true z * probEv law.ν IsCis + switchKernel psw false z * probEv law.ν IsTrans)⁻¹ * _
  ring

theorem trait_law_proof (p : Hap → ℝ) (_hp : InteriorSimplex p) (law : ChromLaw Ω p) (P : Measure Ω₀) [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω)
    (hX : TwoChromosomes P law.ν X X') (Y : Ω₀ → ℝ) (hY : MemLp Y 2 P) (Q : Measure Obs) (hQ : Q = P.map fun o => (genoOf X X' o, Y o)) :
    IsProbabilityMeasure Q ∧ HasGenotypeLaw Q p ∧ (∀ r, MemLp Y r P → MemLp (fun o : Obs => o.2) r Q) ∧
      ∀ g, popMean Q g = ∫ o, Y o ∂P[|{o | genoOf X X' o = g}] ∧ popVar Q g = Var[Y; P[|{o | genoOf X X' o = g}]] := by
  have hYm : AEMeasurable Y P := hY.aestronglyMeasurable.aemeasurable
  have hgeno : Measurable (genoOf X X') := (finite_domain_measurable fun t : (Hap × Ω) × (Hap × Ω) => geno t.1.1 t.2.1).comp (states_measurable hX)
  have hf : AEMeasurable (fun o => (genoOf X X' o, Y o)) P := hgeno.aemeasurable.prodMk hYm
  have mcell (g : Cell) : MeasurableSet {o : Obs | o.1 = g} := measurable_fst (measurableSet_singleton g)
  have hmass (g : Cell) : Q {o : Obs | o.1 = g} = P {o | genoOf X X' o = g} := by
    rw [hQ, Measure.map_apply_of_aemeasurable hf (mcell g)]
    rfl
  have hcell (g : Cell) : cellLaw Q g = (P[|{o | genoOf X X' o = g}]).map Y := by
    have hf' : AEMeasurable (fun o => (genoOf X X' o, Y o)) (P.restrict {o | genoOf X X' o = g}) := hf.restrict
    rw [cellLaw, ProbabilityTheory.cond, ProbabilityTheory.cond, hmass, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_smul _ hYm.restrict]
    congr 1
    rw [hQ, Measure.restrict_map_of_aemeasurable hf (mcell g)]
    exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hf'
  have hYc (g : Cell) : AEMeasurable Y P[|{o | genoOf X X' o = g}] := hYm.restrict.smul_measure _
  refine ⟨hQ ▸ (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance, fun g => ?_, fun r hr => ?_, fun g => ⟨?_, ?_⟩⟩
  · rw [measureReal_def, hmass, ← measureReal_def]
    have h := finite_state_cell_moments P (fun o => (X o, X' o)) (states_measurable hX) (fun t => geno t.1.1 t.2.1 = g) (fun _ => 0) (fun _ => 0) (integrable_zero _ _ _)
      (stateInfo X X') (state_event hX fun h h' => geno h h' = g).1 (state_event hX fun h h' => geno h h' = g).2
    have h1 : P.real {o | genoOf X X' o = g} = probEv law.ν fun h h' => geno h h' = g := by
      simpa only [probEv, genoOf, Fintype.sum_prod_type, Prod.mk.injEq, joint hX] using h.1
    exact h1.trans (probEv_haps law _)
  · rw [hQ]
    exact (memLp_map_measure_iff measurable_snd.aestronglyMeasurable hf).mpr hr
  · rw [popMean, hcell, integral_map (f := fun v : ℝ => v) (hYc g) measurable_id.aestronglyMeasurable]
  · rw [popVar, hcell, variance_map (X := fun v : ℝ => v) measurable_id.aemeasurable (hYc g)]
    rfl

end PhantomEpistasis
