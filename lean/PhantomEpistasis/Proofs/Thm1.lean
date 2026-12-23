-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.CellMeans
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
public import PhantomEpistasis.Proofs.Realize
import Mathlib.Data.Fintype.Lattice

public noncomputable section

namespace PhantomEpistasis
open Finset Matrix

namespace AdditiveModel

/-- The mean on a single chromosome under the independent one-coordinate law. -/
theorem one_allele {p : Hap → ℝ} (hp : InteriorSimplex p) (m β : ℝ)
    (q : Hap → ℝ) (hq : ∀ h, 0 ≤ q h ∧ q h ≤ 1) (h : Hap) :
    m/2 + β*q h = m/2 +
      (∑ ω, bernoulliLaw p (fun _ : Fin 1 => q) h ω *
        untaggedAdd (fun _ : Fin 1 => β) h ω) / p h := by
  have hf := (bernoulliLaw_spec_proof p (fun i => (hp.1 i).le)
    (fun _ : Fin 1 => q) (fun _ => hq)).2.2 0 h (hp.1 h)
  have hm (ω : Fin 1 → Fin 2) :
      bernoulliLaw p (fun _ : Fin 1 => q) h ω * untaggedAdd (fun _ : Fin 1 => β) h ω =
      β * (if ω 0 = 1 then bernoulliLaw p (fun _ : Fin 1 => q) h ω else 0) := by
    simp only [untaggedAdd, Fin.sum_univ_one]
    generalize ω 0 = b
    fin_cases b <;> simp [mul_comm]
  simp_rw [hm, ← mul_sum, mul_div_assoc]
  exact congrArg (fun t => m/2 + β*t) hf.symm

theorem allele_law {p : Hap → ℝ} (hp : InteriorSimplex p) (q : Hap → ℝ)
    (hq : ∀ h, 0 ≤ q h ∧ q h ≤ 1) :
    ∃ law : ChromLaw (Fin 1 → Fin 2) p, law.ν = bernoulliLaw p (fun _ : Fin 1 => q) := by
  obtain ⟨hn,hm,_⟩ := bernoulliLaw_spec_proof p (fun i => (hp.1 i).le)
    (fun _ : Fin 1 => q) (fun _ => hq)
  exact ⟨⟨_,hn,hm⟩,rfl⟩

theorem ordered_allele {p : Hap → ℝ} (hp : InteriorSimplex p) (m β : ℝ) (q : Hap → ℝ)
    (hq : ∀ h, 0 ≤ q h ∧ q h ≤ 1) (h k : Hap) :
    condExp (bernoulliLaw p (fun _ : Fin 1 => q)) (fun i j => i = h ∧ j = k)
      (addValue m (untaggedAdd (fun _ : Fin 1 => β))) = (m/2 + β*q h) + (m/2 + β*q k) := by
  obtain ⟨law,hl⟩ := allele_law hp q hq
  rw [← hl]
  apply ordered hp law m _ (fun i => m/2 + β*q i)
  rw [hl]
  exact one_allele hp m β q hq

theorem rescale (c : Hap → ℝ) :
    ∃ (m β : ℝ) (q : Hap → ℝ), 0 ≤ β ∧ (∀ h, 0 ≤ q h ∧ q h ≤ 1) ∧
      ∀ h, c h = m/2 + β*q h := by
  obtain ⟨u,hu⟩ := Finite.exists_min c
  obtain ⟨v,hv⟩ := Finite.exists_max c
  rcases (hu v).eq_or_lt with h|h
  · refine ⟨2*c u, 0, fun _ => 0, le_rfl, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    intro i
    linarith [hu i, hv i]
  · have hd := sub_pos.mpr h
    refine ⟨2*c u, c v-c u, fun i => (c i-c u)/(c v-c u), hd.le, ?_, ?_⟩
    · intro i
      exact ⟨div_nonneg (sub_nonneg.mpr (hu i)) hd.le,
        (div_le_one hd).mpr (sub_le_sub (hv i) le_rfl)⟩
    · intro i
      rw [mul_div_cancel₀ _ hd.ne']
      ring

end AdditiveModel

open AdditiveModel

theorem thm1_single_variant_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (μ : Cell → ℝ)
    (hμ : μ ∈ Ladd (theta p)) :
    ∃ (μ0 βU : ℝ) (q : Hap → ℝ), 0 ≤ βU ∧ (∀ h, 0 ≤ q h ∧ q h ≤ 1) ∧
      cellMean (bernoulliLaw p (fun _ : Fin 1 => q))
        (addValue μ0 (untaggedAdd (fun _ : Fin 1 => βU))) = μ := by
  let c := fun h : Hap => μ (geno h h)/2
  obtain ⟨m,β,q,hβ,hq,hc⟩ := rescale c
  obtain ⟨law,hl⟩ := allele_law hp q hq
  refine ⟨m,β,q,hβ,hq,?_⟩
  have he (h : Hap) : c h = m/2 +
      (∑ ω, law.ν h ω * untaggedAdd (fun _ : Fin 1 => β) h ω) / p h := by
    rw [hl]
    exact (hc h).trans (one_allele hp m β q hq h)
  rw [← hl]
  obtain ⟨hm,hcorn⟩ := member_corners hp law m _ c he
  apply Realization.means_equal (theta p)
  · exact (show Wvec (theta p) _ = 0 from hm).trans
      (show Wvec (theta p) μ = 0 from hμ).symm
  · intro h
    rw [hcorn]
    unfold c
    ring

theorem thm1_exact_subspace_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (μ : Cell → ℝ) :
    (∃ K : ℕ, 1 ≤ K ∧ ∃ (law : ChromLaw (Fin K → Fin 2) p) (μ0 : ℝ) (β : Fin K → ℝ),
      cellMean law.ν (addValue μ0 (untaggedAdd β)) = μ) ↔ μ ∈ Ladd (theta p) := by
  constructor
  · rintro ⟨K,_,law,m,β,rfl⟩
    exact (member_corners hp law m (untaggedAdd β)
      (fun h => m/2 + (∑ ω, law.ν h ω * untaggedAdd β h ω) / p h) (fun _ => rfl)).1
  · intro hμ
    obtain ⟨m,β,q,_,hq,he⟩ := thm1_single_variant_proof p hp μ hμ
    obtain ⟨law,hl⟩ := allele_law hp q hq
    exact ⟨1, le_rfl, law, m, fun _ => β, by rw [hl]; exact he⟩

theorem thm1_cis_only_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (c : Hap → ℝ) :
    (∀ h h', condExp (tagLaw p) (fun a b => a = h ∧ b = h') (addValue 0 (fun h _ => c h)) =
        c h + c h') ∧
      cellMean (tagLaw p) (addValue 0 (fun h _ => c h)) ∈ Ladd (theta p) ∧
      IAA (cellMean (tagLaw p) (addValue 0 (fun h _ => c h))) =
        2 * (c (0, 0) + c (1, 1) - c (0, 1) - c (1, 0)) := by
  let law : ChromLaw Unit p := ⟨tagLaw p, fun h _ => (hp.1 h).le, fun h => by simp [tagLaw]⟩
  let x := fun (h : Hap) (_ : Unit) => c h
  have ha (h : Hap) : c h = 0/2 + (∑ ω, law.ν h ω * x h ω) / p h := by
    simp [law, tagLaw, x, mul_div_cancel_left₀ _ (hp.1 h).ne']
  obtain ⟨hm,hc⟩ := member_corners hp law 0 x c ha
  refine ⟨ordered hp law 0 x c ha, hm, ?_⟩
  let μ := cellMean law.ν (addValue 0 x)
  have h00 : μ (0,0) = 2*c (0,0) := hc (0,0)
  have h02 : μ (0,2) = 2*c (0,1) := hc (0,1)
  have h20 : μ (2,0) = 2*c (1,0) := hc (1,0)
  have h22 : μ (2,2) = 2*c (1,1) := hc (1,1)
  change IAA μ = _
  rw [IAA,h00,h22,h02,h20]
  ring

theorem thm1_cis_single_variant_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (c : Hap → ℝ)
    (cmin cmax : ℝ) (hmin : IsLeast (Set.range c) cmin) (hmax : IsGreatest (Set.range c) cmax)
    (hlt : cmin < cmax) :
    (∀ h, 0 ≤ (c h - cmin) / (cmax - cmin) ∧ (c h - cmin) / (cmax - cmin) ≤ 1) ∧
      ∀ h h', condExp (bernoulliLaw p (fun _ : Fin 1 => fun k => (c k - cmin) / (cmax - cmin)))
        (fun a b => a = h ∧ b = h')
        (addValue (2 * cmin) (untaggedAdd (fun _ : Fin 1 => cmax - cmin))) = c h + c h' := by
  have hd := sub_pos.mpr hlt
  let q := fun h => (c h - cmin) / (cmax - cmin)
  have hq (h : Hap) : 0 ≤ q h ∧ q h ≤ 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hmin.2 (Set.mem_range_self h))) hd.le,
      (div_le_one hd).mpr (sub_le_sub (hmax.2 (Set.mem_range_self h)) le_rfl)⟩
  refine ⟨hq, ?_⟩
  intro h k
  rw [ordered_allele hp (2*cmin) (cmax-cmin) q hq]
  unfold q
  rw [mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne']
  ring

theorem thm1_cis_product_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (β : ℝ) (h h' : Hap) :
    condExp (bernoulliLaw p (fun _ : Fin 1 => hapVec 0 0 0 1)) (fun a b => a = h ∧ b = h')
        (addValue 0 (untaggedAdd (fun _ : Fin 1 => β))) =
      β * ((h.1.val : ℝ) * h.2.val + (h'.1.val : ℝ) * h'.2.val) := by
  have hq (i : Hap) : 0 ≤ hapVec 0 0 0 1 i ∧ hapVec 0 0 0 1 i ≤ 1 := by
    rcases i with ⟨j,k⟩
    fin_cases j <;> fin_cases k <;> norm_num [hapVec]
  have hbit (i : Hap) : hapVec 0 0 0 1 i = (i.1.val : ℝ) * i.2.val := by
    rcases i with ⟨j,k⟩
    fin_cases j <;> fin_cases k <;> norm_num [hapVec]
  rw [ordered_allele hp _ _ _ hq, hbit, hbit]
  ring

theorem thm1_IAA_arbitrary_proof (θ t : ℝ) : ∃ μ ∈ Ladd θ, IAA μ = t := by
  let μ : Cell → ℝ := fun g =>
    !![t,t/2,0; t/2, θ*t/2, 0; 0,0,0] g.1 g.2
  refine ⟨μ, ?_, by simp [IAA, μ]⟩
  change Wvec θ μ = 0
  funext i
  fin_cases i <;> simp [Wvec, W1, W2, W3, W4, W5, μ] <;> ring

end PhantomEpistasis
