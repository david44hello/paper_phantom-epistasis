-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs
public import PhantomEpistasis.Proofs.Ancestry
public import PhantomEpistasis.Proofs.Boundary
public import PhantomEpistasis.Proofs.Gram
public import PhantomEpistasis.Proofs.Symmetric
public import PhantomEpistasis.Proofs.Thm3Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Short proofs: saturation, attenuation, strict implications, separation, four alleles, the slice limits and several ancestries -/

public noncomputable section

namespace PhantomEpistasis

open Finset Matrix MeasureTheory ProbabilityTheory Filter Topology

theorem thm2A_saturated_unique_proof (μ : Cell → ℝ) :
    ∃! c : Fin 9 → ℝ, μ = saturated (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) := by
  refine ⟨![μ (0, 0), (μ (2, 0) - μ (0, 0)) / 2, (μ (0, 2) - μ (0, 0)) / 2, W2 μ / 2, W1 μ / 2, IAA μ / 4, (W4 μ - W1 μ) / 4, (W3 μ - W2 μ) / 4,
    μ (1, 1) - (μ (0, 0) + (μ (2, 0) - μ (0, 0)) / 2 + (μ (0, 2) - μ (0, 0)) / 2 + W2 μ / 2 + W1 μ / 2 + IAA μ / 4 + (W4 μ - W1 μ) / 4 +
      (W3 μ - W2 μ) / 4)], ?_, ?_⟩
  · funext g
    obtain ⟨i, j⟩ := g
    fin_cases i <;> fin_cases j <;> simp [saturated, W1, W2, W3, W4, IAA] <;> ring
  · intro c hc
    have h00 := congrFun hc (0, 0)
    have h01 := congrFun hc (0, 1)
    have h02 := congrFun hc (0, 2)
    have h10 := congrFun hc (1, 0)
    have h11 := congrFun hc (1, 1)
    have h12 := congrFun hc (1, 2)
    have h20 := congrFun hc (2, 0)
    have h21 := congrFun hc (2, 1)
    have h22 := congrFun hc (2, 2)
    simp [saturated] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    funext i
    fin_cases i <;> simp [W1, W2, W3, W4, IAA] <;> linarith

theorem thm3_switch_monotone_proof (θ₁ θ₂ psw : ℝ) (h1 : θ₁ ∈ Set.Ioo (0 : ℝ) 1) (h2 : θ₂ ∈ Set.Ioo (0 : ℝ) 1) (hpsw0 : 0 < psw) (hpsw1 : psw < 1 / 2)
    (h12 : |θ₁ - 1 / 2| < |θ₂ - 1 / 2|) (c : ℝ → ℝ) (hc : ∀ θ, c θ = θ * (1 - psw) + (1 - θ) * psw) :
    θ₂ * (1 - θ₂) * (1 - 2 * psw) / (c θ₂ * (1 - c θ₂)) < θ₁ * (1 - θ₁) * (1 - 2 * psw) / (c θ₁ * (1 - c θ₁)) := by
  have hsq := sq_lt_sq.mpr h12
  have key (θ : ℝ) (h : θ ∈ Set.Ioo (0 : ℝ) 1) :
      c θ * (1 - c θ) = θ * (1 - θ) + psw * (1 - psw) * (1 - 4 * (θ * (1 - θ))) ∧ 0 < c θ * (1 - c θ) := by
    have hcpos : 0 < c θ := by rw [hc]; nlinarith [mul_pos h.1 (show (0 : ℝ) < 1 - psw by linarith), mul_pos (show (0 : ℝ) < 1 - θ by linarith [h.2]) hpsw0]
    have hcone : 0 < 1 - c θ := by
      rw [hc]
      nlinarith [mul_pos h.1 hpsw0, mul_pos (show (0 : ℝ) < 1 - θ by linarith [h.2]) (show (0 : ℝ) < 1 - psw by linarith)]
    exact ⟨by rw [hc]; ring, mul_pos hcpos hcone⟩
  obtain ⟨e1, p1⟩ := key θ₁ h1
  obtain ⟨e2, p2⟩ := key θ₂ h2
  rw [div_lt_div_iff₀ p2 p1, e1, e2]
  have hs : 0 < psw * (1 - psw) * (1 - 2 * psw) := by
    have : 0 < 1 - psw := by linarith
    have : 0 < 1 - 2 * psw := by linarith
    positivity
  have hd : 0 < θ₁ * (1 - θ₁) - θ₂ * (1 - θ₂) := by nlinarith
  nlinarith [mul_pos hs hd]

theorem thm4_triangle_not_gram_proof :
    |2 * (3 / 2 : ℝ)| ≤ 1 / 2 * (min (Real.sqrt 1 + Real.sqrt 1) (Real.sqrt 1 + Real.sqrt 1)) ^ 2 +
        (1 - 1 / 2) * (min (Real.sqrt 1 + Real.sqrt 1) (Real.sqrt 1 + Real.sqrt 1)) ^ 2 ∧
      ¬ ∃ l1sq l2sq : ℝ, 0 ≤ l1sq ∧ 0 ≤ l2sq ∧ |2 * (3 / 2 : ℝ)| = 1 / 2 * l1sq + (1 - 1 / 2) * l2sq ∧ (gramMat 1 1 1 1 l1sq l2sq).PosSemidef := by
  constructor
  · rw [Real.sqrt_one, min_self, abs_of_pos (by norm_num)]
    norm_num
  · rintro ⟨l1, l2, h1, h2, h5, hG⟩
    have h := (thm4_gram_implies_proof 1 1 1 1 l1 l2 zero_le_one zero_le_one zero_le_one zero_le_one h1 h2 hG).2.2
    rw [abs_of_pos (by norm_num)] at h5
    linarith

theorem thm4_euler_not_gram_proof (θ : ℝ) (hθ0 : 0 < θ) (_hθ1 : θ < 1) :
    (|2 * (θ / 2)| = θ * 1 + (1 - θ) * 0 ∧ (1 : ℝ) + 0 ≤ 1 + 0 + 0 + 0) ∧
      ¬ ∃ l1sq l2sq : ℝ, 0 ≤ l1sq ∧ 0 ≤ l2sq ∧ |2 * (θ / 2)| = θ * l1sq + (1 - θ) * l2sq ∧ (gramMat 1 0 0 0 l1sq l2sq).PosSemidef := by
  have habs : |2 * (θ / 2)| = θ := by rw [mul_div_cancel₀ _ (two_ne_zero), abs_of_pos hθ0]
  refine ⟨⟨by rw [habs]; ring, by norm_num⟩, ?_⟩
  rintro ⟨l1, l2, h1, h2, h5, hG⟩
  obtain ⟨ha, hb, _⟩ := thm4_gram_implies_proof 1 0 0 0 l1 l2 zero_le_one le_rfl le_rfl le_rfl h1 h2 hG
  simp at ha hb
  have e1 : l1 = 0 := le_antisymm ha h1
  have e2 : l2 = 0 := le_antisymm hb h2
  rw [habs, e1, e2] at h5
  simp at h5
  exact hθ0.ne' h5

/-- A conditional allele frequency lies in `[0, 1]`. -/
theorem condFreq_mem {p : Hap → ℝ} (hp : InteriorSimplex p) {K : ℕ} (law : ChromLaw (Fin K → Fin 2) p) (k : Fin K) (h : Hap) :
    0 ≤ condFreq law.ν p k h ∧ condFreq law.ν p k h ≤ 1 := by
  constructor
  · exact div_nonneg (sum_nonneg fun ω _ => ite_nonneg (law.nonneg h ω) le_rfl) (hp.1 h).le
  · rw [condFreq, div_le_one (hp.1 h), ← law.marg h]
    refine sum_le_sum fun ω _ => ?_
    split_ifs
    exacts [le_rfl, law.nonneg h ω]

/-- Dominance deviations of one sign give a vector of the cone. -/
theorem domW_mem_cone (θ : ℝ) {K : ℕ} (q : Fin K → Hap → ℝ) (d : Fin K → ℝ) (hq : ∀ k h, 0 ≤ q k h ∧ q k h ≤ 1)
    (hd : (∀ k, 0 ≤ d k) ∨ (∀ k, d k ≤ 0)) : domW θ q d ∈ Kquad θ := by
  rcases hd with hd | hd
  · exact Or.inl ⟨K, q, d, hq, hd, rfl⟩
  · refine Or.inr ⟨K, q, -d, hq, fun k => neg_nonneg.mpr (hd k), ?_⟩
    funext i
    fin_cases i <;> simp [domW, sum_neg_distrib]

theorem thm4_separation_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (hD : LD p ≠ 0) (μ0 α1 α2 βAA : ℝ) (hβ : βAA ≠ 0) {K : ℕ}
    (law : ChromLaw (Fin K → Fin 2) p) (m : ℝ) (a d : Fin K → ℝ) (hd : (∀ k, 0 ≤ d k) ∨ (∀ k, d k ≤ 0)) :
    cellMean law.ν (domValue m a d) ≠ saturated μ0 α1 α2 0 0 βAA 0 0 0 := by
  intro h
  apply (thm4_pure_outside_proof p hp μ0 α1 α2 βAA hD hβ).2.2
  rw [← h, thm4_W_dom_proof p hp law m a d]
  exact domW_mem_cone _ _ _ (condFreq_mem hp law) hd

/-- Alleles that are functions of the haplotype have no other state of positive probability. -/
theorem deterministic_state {p : Hap → ℝ} {K : ℕ} {q : Fin K → Hap → ℝ} (hq : ∀ k h, q k h = 0 ∨ q k h = 1) {h : Hap} {ω : Fin K → Fin 2}
    (hω : bernoulliLaw p q h ω ≠ 0) (k : Fin K) : ((ω k).val : ℝ) = q k h := by
  have hk := prod_ne_zero_iff.mp (right_ne_zero_of_mul hω) k (mem_univ k)
  rcases hq k h with h0 | h1
  · have : ω k ≠ 1 := fun e => by simp [e, h0] at hk
    have : ω k = 0 := by omega
    simp [this, h0]
  · have : ω k = 1 := by
      by_contra e
      simp [e, h1] at hk
    simp [this, h1]

theorem thm4_K4_pointwise_proof (p : Hap → ℝ) (_hp : InteriorSimplex p) (K : ℕ) (hK : 4 ≤ K) :
    ∃ (q : Fin K → Hap → ℝ) (a d : Fin K → ℝ), (∀ k h, q k h = 0 ∨ q k h = 1) ∧
      ∀ h ω h' ω', bernoulliLaw p q h ω ≠ 0 → bernoulliLaw p q h' ω' ≠ 0 → domValue 0 a d h ω h' ω' = ((geno h h').1.val : ℝ) * (geno h h').2.val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  let q : Fin (4 + m) → Hap → ℝ := fun k h => if k.val = 2 * h.1.val + h.2.val then 1 else 0
  let a : Fin (4 + m) → ℝ := fun k => if k.val = 3 then 2 else 0
  let d : Fin (4 + m) → ℝ := fun k => if k.val = 0 ∨ k.val = 3 then -1 / 2 else if k.val = 1 ∨ k.val = 2 then 1 / 2 else 0
  have hq : ∀ k h, q k h = 0 ∨ q k h = 1 := fun k h => by unfold q; split_ifs <;> simp
  refine ⟨q, a, d, hq, fun h ω h' ω' hω hω' => ?_⟩
  have e := deterministic_state hq hω
  have e' := deterministic_state hq hω'
  have sums : ∀ k, (if (ω k).val + (ω' k).val = 1 then (1 : ℝ) else 0) = if q k h + q k h' = 1 then 1 else 0 := by
    intro k
    rw [← e k, ← e' k]
    norm_cast
  unfold domValue
  simp_rw [e, e', sums]
  rw [Fin.sum_univ_add]
  have tail : ∑ i : Fin m, (a (Fin.natAdd 4 i) * (q (Fin.natAdd 4 i) h + q (Fin.natAdd 4 i) h') +
      d (Fin.natAdd 4 i) * if q (Fin.natAdd 4 i) h + q (Fin.natAdd 4 i) h' = 1 then 1 else 0) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have ha : a (Fin.natAdd 4 i) = 0 := by
      simp only [a, Fin.val_natAdd]
      rw [ite_eq_right (by omega)]
    have hd : d (Fin.natAdd 4 i) = 0 := by
      simp only [d, Fin.val_natAdd]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ha, hd]
    ring
  rw [tail, Fin.sum_univ_four]
  clear tail sums e e' hω hω'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨k1, k2⟩ := h'
  simp only [q, a, d, Fin.val_castAdd]
  fin_cases h1 <;> fin_cases h2 <;> fin_cases k1 <;> fin_cases k2 <;> norm_num [geno]

/-- The four alleles that mark the haplotypes, in the order `00, 01, 10, 11`. -/
theorem k4Q_value {p : Hap → ℝ} {h h' : Hap} {ω ω' : Fin 4 → Fin 2} (hω : bernoulliLaw p k4Q h ω ≠ 0) (hω' : bernoulliLaw p k4Q h' ω' ≠ 0) :
    domValue 0 ![0, 0, 0, 2] ![-1 / 2, 1 / 2, 1 / 2, -1 / 2] h ω h' ω' = ((geno h h').1.val : ℝ) * (geno h h').2.val := by
  have hq : ∀ k h, k4Q k h = 0 ∨ k4Q k h = 1 := by
    intro k h
    obtain ⟨h1, h2⟩ := h
    fin_cases k <;> fin_cases h1 <;> fin_cases h2 <;> simp [k4Q, hapVec]
  have e := deterministic_state hq hω
  have e' := deterministic_state hq hω'
  have sums : ∀ k, (if (ω k).val + (ω' k).val = 1 then (1 : ℝ) else 0) = if k4Q k h + k4Q k h' = 1 then 1 else 0 := by
    intro k
    rw [← e k, ← e' k]
    norm_cast
  unfold domValue
  simp_rw [e, e', sums]
  rw [Fin.sum_univ_four]
  obtain ⟨h1, h2⟩ := h
  obtain ⟨k1, k2⟩ := h'
  fin_cases h1 <;> fin_cases h2 <;> fin_cases k1 <;> fin_cases k2 <;> norm_num [k4Q, hapVec, geno]

theorem thm4_K4_same_law_proof {Ω₀ : Type*} [MeasurableSpace Ω₀] (p : Hap → ℝ) (_hp : InteriorSimplex p) (P : Measure Ω₀) [IsProbabilityMeasure P]
    (X X' : Ω₀ → Hap × (Fin 4 → Fin 2)) (hX : TwoChromosomes P (bernoulliLaw p k4Q) X X') (ε : Ω₀ → ℝ) (_hε : Measurable ε) (Ydom Yepi : Ω₀ → ℝ)
    (hdom : ∀ o, Ydom o = domValue 0 ![0, 0, 0, 2] ![-1 / 2, 1 / 2, 1 / 2, -1 / 2] (X o).1 (X o).2 (X' o).1 (X' o).2 + ε o)
    (hepi : ∀ o, Yepi o = ((genoOf X X' o).1.val : ℝ) * (genoOf X X' o).2.val + ε o) :
    Ydom =ᵐ[P] Yepi ∧ P.map (fun o => (X o, X' o, Ydom o)) = P.map (fun o => (X o, X' o, Yepi o)) := by
  have support (Z : Ω₀ → Hap × (Fin 4 → Fin 2)) (hZ : ∀ h ω, P.real {o | Z o = (h, ω)} = bernoulliLaw p k4Q h ω) :
      ∀ᵐ o ∂P, bernoulliLaw p k4Q (Z o).1 (Z o).2 ≠ 0 := by
    have hall : ∀ᵐ o ∂P, ∀ s : Hap × (Fin 4 → Fin 2), bernoulliLaw p k4Q s.1 s.2 = 0 → Z o ≠ s := by
      rw [ae_all_iff]
      intro s
      by_cases hs : bernoulliLaw p k4Q s.1 s.2 = 0
      · have h0 := hZ s.1 s.2
        rw [hs, measureReal_eq_zero_iff] at h0
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with o ho _ e
        exact ho e
      · exact Eventually.of_forall fun o h => absurd h hs
    filter_upwards [hall] with o ho h0
    exact ho (Z o) h0 rfl
  have hae : Ydom =ᵐ[P] Yepi := by
    filter_upwards [support X hX.law_fst, support X' hX.law_snd] with o h h'
    rw [hdom, hepi, k4Q_value h h']
    rfl
  refine ⟨hae, Measure.map_congr ?_⟩
  filter_upwards [hae] with o ho
  rw [ho]

theorem thm5B_SW5_sup_proof :
    IsLUB (SW5 '' {p | InteriorSimplex p}) (1 / 4) ∧
      ContinuousOn (fun p : Hap → ℝ => 4 * LD p ^ 2 / ((p (0, 0) + p (1, 1)) ^ 2 + (p (0, 1) + p (1, 0)) ^ 2)) {p | Simplex p} := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [thm5B_SW5_proof p hp]
    exact (thm5B_SW5_bound_proof p ⟨fun h => (hp.1 h).le, hp.2⟩).1
  · intro b hb
    have hlim : Tendsto (fun r : ℝ => r ^ 2 / (2 * (1 + r ^ 2))) (𝓝[<] 1) (𝓝 (1 / 4)) := by
      have hc : ContinuousAt (fun r : ℝ => r ^ 2 / (2 * (1 + r ^ 2))) 1 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      have h1 := hc.tendsto
      norm_num at h1
      exact (h1.mono_left nhdsWithin_le_nhds).trans (by norm_num)
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    obtain ⟨hin, _, _, _, hS, _⟩ := thm5B_SW5_slice_proof r (by linarith [hr.1]) hr.2
    rw [← hS]
    exact hb ⟨symP r, hin, rfl⟩
  · refine ContinuousOn.div (by unfold LD; fun_prop) (by fun_prop) ?_
    intro p hp
    have hs := hp.2
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hs
    nlinarith [sq_nonneg (p (0, 0) + p (1, 1) - (p (0, 1) + p (1, 0)))]

theorem thm5B_Squad_slice_limit_proof : Tendsto (fun r : ℝ => Squad (symP r)) (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousAt (fun r : ℝ => r ^ 2 * (1 - r) ^ 2 / (4 * (5 * r ^ 2 + 2 * r + 1))) 1 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h1 := hc.tendsto
  norm_num at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact (thm5B_Squad_slice_proof r hr.1 hr.2).1.symm

theorem thm5B_pstar_proof (ps : Hap → ℝ) (hps : ps = hapVec (1 / 2) (1 / 4) (1 / 4) 0) :
    freq1 ps = 1 / 4 ∧ freq2 ps = 1 / 4 ∧ LD ps = -(1 / 16) ∧ LD ps ^ 2 / (freq1 ps * (1 - freq1 ps) * freq2 ps * (1 - freq2 ps)) = 1 / 9 ∧
      |LD ps| / min (freq1 ps * freq2 ps) ((1 - freq1 ps) * (1 - freq2 ps)) = 1 ∧ theta ps = 0 := by
  have h1 : freq1 ps = 1 / 4 := by rw [hps]; norm_num [freq1, hapVec]
  have h2 : freq2 ps = 1 / 4 := by rw [hps]; norm_num [freq2, hapVec]
  have h3 : LD ps = -(1 / 16) := by rw [hps]; norm_num [LD, hapVec]
  refine ⟨h1, h2, h3, by rw [h1, h2, h3]; norm_num, ?_, by rw [hps]; norm_num [theta, hapVec]⟩
  rw [h1, h2, h3, abs_neg, abs_of_pos (by norm_num), min_eq_left (by norm_num)]
  norm_num

theorem thm6_noncentrality_pos_proof {A : Type*} [Fintype A] (ps : A → Hap → ℝ) (hps : ∀ a, InteriorSimplex (ps a)) (w σ : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hσ : ∀ a, 0 < σ a) (Ntot βAA : ℝ) (hN : 0 < Ntot) (hβ : βAA ≠ 0) (hinf : ∃ a, LD (ps a) ≠ 0 ∧ 0 < w a) :
    0 < Ntot * ∑ a, w a * ((βAA / σ a) ^ 2 * SW5 (ps a)) ∧ 0 < Ntot * ∑ a, w a * ((βAA / σ a) ^ 2 * Squad (ps a)) := by
  obtain ⟨b, hb, hwb⟩ := hinf
  have scale (a : A) : 0 < (βAA / σ a) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hβ (hσ a).ne')
  have total (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) (hfb : 0 < f b) : 0 < Ntot * ∑ a, w a * ((βAA / σ a) ^ 2 * f a) :=
    mul_pos hN (sum_pos' (fun a _ => mul_nonneg (hw a) (mul_nonneg (scale a).le (hf a))) ⟨b, mem_univ b, mul_pos hwb (mul_pos (scale b) hfb)⟩)
  refine ⟨total _ (fun a => ?_) ?_, total _ (fun a => Efficiency.squad_nonneg (hps a)) (Efficiency.squad_pos (hps b) hb)⟩
  · rw [thm5B_SW5_proof _ (hps a)]
    positivity
  · rw [thm5B_SW5_proof _ (hps b)]
    have h00 := (hps b).1 (0, 0)
    have h11 := (hps b).1 (1, 1)
    positivity

theorem thm6_two_ancestries_proof (pa pb : Hap → ℝ) (ha : InteriorSimplex pa) (hb : InteriorSimplex pb) (hDa : LD pa ≠ 0) (hDb : LD pb ≠ 0)
    (μa α1a α2a μb α1b α2b βAA : ℝ) :
    W5 (theta pa) (saturated μa α1a α2a 0 0 βAA 0 0 0) / (1 - 2 * theta pa) = βAA ∧
      W5 (theta pb) (saturated μb α1b α2b 0 0 βAA 0 0 0) / (1 - 2 * theta pb) = βAA := by
  have one (p : Hap → ℝ) (hp : InteriorSimplex p) (hD : LD p ≠ 0) (m x y : ℝ) :
      W5 (theta p) (saturated m x y 0 0 βAA 0 0 0) / (1 - 2 * theta p) = βAA := by
    rw [div_eq_iff (Efficiency.phase_ne_zero hp hD)]
    simp [W5, saturated]
    ring
  exact ⟨one pa ha hDa _ _ _, one pb hb hDb _ _ _⟩

end PhantomEpistasis
