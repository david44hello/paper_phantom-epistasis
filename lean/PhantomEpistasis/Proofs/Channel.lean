-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Real
public import PhantomEpistasis.Proofs.SampleVariance
public import PhantomEpistasis.Proofs.SecondMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace PhantomEpistasis

open Finset Matrix MeasureTheory ProbabilityTheory Filter Topology Asymptotics

private theorem channel_interior : InteriorSimplex (symP 0) := by
  constructor
  · intro h
    simp only [symP]
    split_ifs <;> norm_num
  · norm_num [symP, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem channel_genotype_positive {Q : Measure Obs}
    (hG : HasGenotypeLaw Q (symP 0)) :
    ∀ g, 0 < Q.real {o | o.1 = g} := by
  intro g
  rw [hG g]
  exact cell_mass_pos channel_interior g

private theorem channel_population_identity {Ω : Type*} [Fintype Ω]
    (law : ChromLaw Ω (symP 0)) (μ0 : ℝ) (x : Hap → Ω → ℝ)
    (σε2 : ℝ) (Q : Measure Obs)
    (hmean : popMean Q = cellMean law.ν (addValue μ0 x))
    (hvar : popVar Q = cellVar law.ν (addValue μ0 x) σε2) :
    dVar (1 / 2) (popVar Q) = IAA (popMean Q) ^ 2 / 16 := by
  have h := (thm3_variance_identity_proof (symP 0) channel_interior
    law μ0 x σε2 (popMean Q) (popVar Q) hmean hvar).1
  have ht : theta (symP 0) = (1 / 2 : ℝ) := by
    norm_num [theta, symP]
  rw [ht] at h
  nlinarith [h]

private noncomputable def channelWeight (g : Cell) : ℝ :=
  if g = (1, 1) then 1
  else if g = (0, 0) ∨ g = (2, 2) ∨ g = (0, 2) ∨ g = (2, 0) then
    -(1 / 4)
  else 0

private theorem channelWeight_sum (v : Cell → ℝ) :
    ∑ g, channelWeight g * v g = dVar (1 / 2) v := by
  simp [channelWeight, dVar, Fintype.sum_prod_type, Fin.sum_univ_three]
  <;> ring

private noncomputable def pooledDof (m : Cell → ℕ) : ℝ :=
  ∑ g with g ≠ (1, 1), ((m g : ℝ) - 1)

private noncomputable def pooledWeight (m : Cell → ℕ) (g : Cell) : ℝ :=
  if g = (1, 1) then 1
  else -((m g : ℝ) - 1) / pooledDof m

private theorem pooledWeight_sum (m : Cell → ℕ) (v : Cell → ℝ) :
    ∑ g, pooledWeight m g * v g =
      v (1, 1) -
        (∑ g with g ≠ (1, 1), ((m g : ℝ) - 1) * v g) / pooledDof m := by
  simp [pooledWeight, pooledDof, Finset.sum_filter,
    Fintype.sum_prod_type, Fin.sum_univ_three, div_eq_mul_inv]
  <;> ring

private theorem pooledWeight_sample {N : ℕ} (s : Fin N → Obs) :
    ∑ g, pooledWeight (count s) g * sampleVar s g =
      sampleVar s (1, 1) - pooledVar s := by
  rw [pooledWeight_sum]
  rfl

private theorem pooledDof_pos (m : Cell → ℕ) (hm : ∀ g, 2 ≤ m g) :
    0 < pooledDof m := by
  have ht (g : Cell) : 0 < (m g : ℝ) - 1 := by
    have hc : (2 : ℝ) ≤ (m g : ℝ) := by
      exact_mod_cast hm g
    linarith
  unfold pooledDof
  exact Finset.sum_pos'
    (fun g _ => le_of_lt (ht g))
    ⟨(0, 0), by simp, ht (0, 0)⟩

private theorem pooledWeight_population (m : Cell → ℕ)
    (hm : ∀ g, 2 ≤ m g) (v : Cell → ℝ)
    (hbase : ∀ g, g ≠ (1, 1) → v g = v (0, 0)) :
    ∑ g, pooledWeight m g * v g = dVar (1 / 2) v := by
  have hnum :
      (∑ g with g ≠ (1, 1), ((m g : ℝ) - 1) * v g) =
        pooledDof m * v (0, 0) := by
    simp only [pooledDof, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g hg
    rw [hbase g (Finset.mem_filter.mp hg).2]
  have hS : pooledDof m ≠ 0 := ne_of_gt (pooledDof_pos m hm)
  have hcancel :
      pooledDof m * v (0, 0) / pooledDof m = v (0, 0) := by
    field_simp [hS]
  rw [pooledWeight_sum, hnum, hcancel]
  have h22 := hbase (2, 2) (by decide)
  have h02 := hbase (0, 2) (by decide)
  have h20 := hbase (2, 0) (by decide)
  rw [dVar, h22, h02, h20]
  ring

private theorem eventually_channel_counts (n : ℕ → Cell → ℕ)
    (hn : ∀ g, Tendsto (fun N : ℕ => (n N g : ℝ) / N)
      atTop (𝓝 (cellProb (symP 0) g))) :
    ∀ᶠ N in atTop, ∀ g, 2 ≤ n N g := by
  apply Filter.eventually_all.mpr
  intro g
  have hp : 0 < cellProb (symP 0) g :=
    cell_mass_pos channel_interior g
  have hr :
      ∀ᶠ N : ℕ in atTop,
        cellProb (symP 0) g / 2 < (n N g : ℝ) / N :=
    (hn g).eventually (lt_mem_nhds (by linarith :
      cellProb (symP 0) g / 2 < cellProb (symP 0) g))
  have hcast :
      Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlarge :
      ∀ᶠ N : ℕ in atTop, 4 / cellProb (symP 0) g < (N : ℝ) :=
    hcast.eventually (eventually_gt_atTop (4 / cellProb (symP 0) g))
  filter_upwards [hr, hlarge] with N hr hlarge
  have hNpos : 0 < (N : ℝ) :=
    lt_trans (div_pos (by norm_num) hp) hlarge
  have hb : 4 < (N : ℝ) * cellProb (symP 0) g :=
    (div_lt_iff₀ hp).mp hlarge
  have hc :
      cellProb (symP 0) g / 2 * (N : ℝ) < (n N g : ℝ) :=
    (lt_div_iff₀ hNpos).mp hr
  have hm : (2 : ℝ) ≤ (n N g : ℝ) := by
    nlinarith
  exact_mod_cast hm

private noncomputable def pooledLimitWeight (g : Cell) : ℝ :=
  if g = (1, 1) then 1 else -cellProb (symP 0) g / (3 / 4)

private theorem pooledWeight_tendsto (n : ℕ → Cell → ℕ)
    (hn : ∀ g, Tendsto (fun N : ℕ => (n N g : ℝ) / N)
      atTop (𝓝 (cellProb (symP 0) g))) (g : Cell) :
    Tendsto (fun N => pooledWeight (n N) g)
      atTop (𝓝 (pooledLimitWeight g)) := by
  have hrec :
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hd (g : Cell) :
      Tendsto (fun N : ℕ => ((n N g : ℝ) - 1) / N)
        atTop (𝓝 (cellProb (symP 0) g)) := by
    simpa only [sub_div, one_div, sub_zero] using (hn g).sub hrec
  have hp :
      (∑ g with g ≠ (1, 1), cellProb (symP 0) g) = (3 / 4 : ℝ) := by
    norm_num [Finset.sum_filter, cellProb, geno, symP,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  have hsum :
      Tendsto (fun N : ℕ => pooledDof (n N) / N)
        atTop (𝓝 (3 / 4 : ℝ)) := by
    have hs := tendsto_finsetSum
      (Finset.univ.filter (fun g : Cell => g ≠ (1, 1)))
      (fun g _ => hd g)
    simpa only [← Finset.sum_div, pooledDof, hp] using hs
  by_cases hg : g = (1, 1)
  · simp only [pooledWeight, pooledLimitWeight, ite_eq_left hg]
    exact tendsto_const_nhds
  · simp only [pooledWeight, pooledLimitWeight, ite_eq_right hg]
    have h := (hd g).neg.div hsum (by norm_num : (3 / 4 : ℝ) ≠ 0)
    have heq :
        (fun N : ℕ =>
          -(((n N g : ℝ) - 1) / (N : ℝ)) /
            (pooledDof (n N) / (N : ℝ))) =ᶠ[atTop]
        (fun N : ℕ => -((n N g : ℝ) - 1) / pooledDof (n N)) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by
        have hN0' : N ≠ 0 := by omega
        exact_mod_cast hN0'
      by_cases hS : pooledDof (n N) = 0
      · simp [hS]
      · field_simp [hN0, hS] <;> ring
    exact (tendsto_congr' heq).mp h

private theorem channelWeight_variance_constant (σ : ℝ) :
    (∑ g, channelWeight g ^ 2 *
      (2 * σ ^ 4 / cellProb (symP 0) g)) = 16 * σ ^ 4 := by
  norm_num [channelWeight, cellProb, geno, symP,
    Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  <;> ring

private theorem pooledWeight_variance_constant (σ : ℝ) :
    (∑ g, pooledLimitWeight g ^ 2 *
      (2 * σ ^ 4 / cellProb (symP 0) g)) = 32 / 3 * σ ^ 4 := by
  norm_num [pooledLimitWeight, cellProb, geno, symP,
    Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  <;> ring

private noncomputable def channelVariance
    (v e : Cell → ℝ) (m : Cell → ℕ) (w : Cell → ℝ) : ℝ :=
  ∑ g, w g ^ 2 *
    (2 * v g ^ 2 / ((m g : ℝ) - 1) + e g / m g)

/-- The remaining analytic step, separated from all model and measure arguments. -/
private theorem channel_analytic_limits
    (v e : ℕ → Cell → ℝ) (I : ℕ → ℝ)
    (n : ℕ → Cell → ℕ) (w : ℕ → Cell → ℝ) (a : Cell → ℝ)
    (c σ K : ℝ) (hσ : 0 < σ)
    (hI : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ) * I N)
      atTop (𝓝 c))
    (hv : ∀ g, Tendsto (fun N => v N g) atTop (𝓝 (σ ^ 2)))
    (he : ∀ g, Tendsto (fun N => e N g) atTop (𝓝 0))
    (hn : ∀ g, Tendsto (fun N : ℕ => (n N g : ℝ) / N)
      atTop (𝓝 (cellProb (symP 0) g)))
    (hw : ∀ g, Tendsto (fun N => w N g) atTop (𝓝 (a g)))
    (hK : (∑ g, a g ^ 2 *
      (2 * σ ^ 4 / cellProb (symP 0) g)) = K)
    (hKpos : 0 < K) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) * channelVariance (v N) (e N) (n N) (w N))
      atTop (𝓝 K) ∧
    Tendsto (fun N : ℕ =>
      (I N ^ 2 / 16) ^ 2 /
        channelVariance (v N) (e N) (n N) (w N))
      atTop (𝓝 ((c ^ 4 / 256) / K)) := by
  have hrec :
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hd (g : Cell) :
      Tendsto (fun N : ℕ => ((n N g : ℝ) - 1) / N)
        atTop (𝓝 (cellProb (symP 0) g)) := by
    simpa only [sub_div, one_div, sub_zero] using (hn g).sub hrec
  have hdinv (g : Cell) :
      Tendsto (fun N : ℕ => (N : ℝ) / ((n N g : ℝ) - 1))
        atTop (𝓝 ((cellProb (symP 0) g)⁻¹)) := by
    simpa only [inv_div] using
      (hd g).inv₀ (ne_of_gt (cell_mass_pos channel_interior g))
  have hninv (g : Cell) :
      Tendsto (fun N : ℕ => (N : ℝ) / n N g)
        atTop (𝓝 ((cellProb (symP 0) g)⁻¹)) := by
    simpa only [inv_div] using
      (hn g).inv₀ (ne_of_gt (cell_mass_pos channel_interior g))
  have hterm (g : Cell) :
      Tendsto (fun N : ℕ => w N g ^ 2 *
        (2 * v N g ^ 2 * ((N : ℝ) / ((n N g : ℝ) - 1)) +
          e N g * ((N : ℝ) / n N g)))
        atTop (𝓝 (a g ^ 2 *
          (2 * σ ^ 4 / cellProb (symP 0) g))) := by
    have hv2 :
        Tendsto (fun N : ℕ => 2 * v N g ^ 2)
          atTop (𝓝 (2 * (σ ^ 2) ^ 2)) :=
      tendsto_const_nhds.mul ((hv g).pow 2)
    have hh := ((hw g).pow 2).mul
      ((hv2.mul (hdinv g)).add ((he g).mul (hninv g)))
    have hsquare : (σ ^ 2) ^ 2 = σ ^ 4 := by ring
    simpa only [hsquare, zero_mul, add_zero, div_eq_mul_inv] using hh
  have hscale (N : ℕ) :
      (N : ℝ) * channelVariance (v N) (e N) (n N) (w N) =
        ∑ g, w N g ^ 2 *
          (2 * v N g ^ 2 * ((N : ℝ) / ((n N g : ℝ) - 1)) +
            e N g * ((N : ℝ) / n N g)) := by
    simp only [channelVariance, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    ring
  have hvariance :
      Tendsto (fun N : ℕ =>
        (N : ℝ) * channelVariance (v N) (e N) (n N) (w N))
        atTop (𝓝 K) := by
    simpa only [hscale, hK] using
      (tendsto_finsetSum Finset.univ (fun g _ => hterm g))
  have hfour (N : ℕ) :
      ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  have hnum :
      Tendsto (fun N : ℕ =>
        ((N : ℝ) ^ (1 / 4 : ℝ) * I N) ^ 4 / 256)
        atTop (𝓝 (c ^ 4 / 256)) :=
    (hI.pow 4).div tendsto_const_nhds (by norm_num)
  have hratio := hnum.div hvariance (ne_of_gt hKpos)
  have heq :
      (fun N : ℕ =>
        (((N : ℝ) ^ (1 / 4 : ℝ) * I N) ^ 4 / 256) /
          ((N : ℝ) * channelVariance (v N) (e N) (n N) (w N))) =ᶠ[atTop]
      (fun N : ℕ =>
        (I N ^ 2 / 16) ^ 2 /
          channelVariance (v N) (e N) (n N) (w N)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by
      have hN0' : N ≠ 0 := by omega
      exact_mod_cast hN0'
    rw [mul_pow, hfour N]
    by_cases hV : channelVariance (v N) (e N) (n N) (w N) = 0
    · simp [hV]
    · field_simp [hN0, hV] <;> ring
  exact ⟨hvariance, (tendsto_congr' heq).mp hratio⟩

private theorem channel_transfer
    (Q : ℕ → Measure Obs) (n : ℕ → Cell → ℕ)
    (X : ∀ N : ℕ, (Fin N → Obs) → ℝ)
    (I V : ℕ → ℝ) (L T : ℝ)
    (hm : ∀ᶠ N in atTop,
      (∫ s, X N s ∂(sampleLaw (Q N) N)[|countsAre N (n N)]) =
        I N ^ 2 / 16 ∧
      Var[X N; (sampleLaw (Q N) N)[|countsAre N (n N)]] = V N)
    (hv : Tendsto (fun N : ℕ => (N : ℝ) * V N) atTop (𝓝 L))
    (hnc : Tendsto (fun N : ℕ => (I N ^ 2 / 16) ^ 2 / V N)
      atTop (𝓝 T)) :
    (∀ᶠ N in atTop,
      (∫ s, X N s ∂(sampleLaw (Q N) N)[|countsAre N (n N)]) =
        I N ^ 2 / 16) ∧
    Tendsto (fun N : ℕ =>
      (N : ℝ) * Var[X N; (sampleLaw (Q N) N)[|countsAre N (n N)]])
      atTop (𝓝 L) ∧
    Tendsto (fun N : ℕ =>
      (∫ s, X N s ∂(sampleLaw (Q N) N)[|countsAre N (n N)]) ^ 2 /
        Var[X N; (sampleLaw (Q N) N)[|countsAre N (n N)]])
      atTop (𝓝 T) := by
  refine ⟨hm.mono (fun _ h => h.1), ?_, ?_⟩
  · have heq :
        (fun N : ℕ => (N : ℝ) * V N) =ᶠ[atTop]
        (fun N : ℕ =>
          (N : ℝ) *
            Var[X N; (sampleLaw (Q N) N)[|countsAre N (n N)]]) := by
      filter_upwards [hm] with N h
      rw [h.2]
    exact (tendsto_congr' heq).mp hv
  · have heq :
        (fun N : ℕ => (I N ^ 2 / 16) ^ 2 / V N) =ᶠ[atTop]
        (fun N : ℕ =>
          (∫ s, X N s ∂(sampleLaw (Q N) N)[|countsAre N (n N)]) ^ 2 /
            Var[X N; (sampleLaw (Q N) N)[|countsAre N (n N)]]) := by
      filter_upwards [hm] with N h
      rw [h.1, h.2]
    exact (tendsto_congr' heq).mp hnc

/-- Theorem 5B(4): additive models with `D = 0`, `f₁ = f₂ = ½` and `N^{1/4} I_AA → c`, cell variances tending to `σ² > 0`, fourth-moment excess tending to `0`, and counts
with `n_g/N → P_g`. The contrast `s²₁₁ - ¼(s²₀₀ + s²₂₂ + s²₀₂ + s²₂₀)` has mean `Δ_Var(1, 1) = I_AA²/16`, its variance times `N` tends to `16σ⁴`, and its non-centrality tends to
`(c/σ)⁴/4096`, the limit of `N (I_AA/σ)⁴/4096`. -/
theorem thm5B_variance_channel_law_proof {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (law : ∀ N, ChromLaw (Ω N) (symP 0)) (μ0 : ℕ → ℝ) (x : ∀ N, Hap → Ω N → ℝ) (σε2 : ℕ → ℝ) (hσε : ∀ N, 0 ≤ σε2 N)
    (Q : ℕ → Measure Obs) [∀ N, IsProbabilityMeasure (Q N)] (hG : ∀ N, HasGenotypeLaw (Q N) (symP 0)) (hL4 : ∀ N, MemLp (fun o : Obs => o.2) 4 (Q N))
    (hmean : ∀ N, popMean (Q N) = cellMean (law N).ν (addValue (μ0 N) (x N))) (hvar : ∀ N, popVar (Q N) = cellVar (law N).ν (addValue (μ0 N) (x N)) (σε2 N))
    (c σ : ℝ) (hσ : 0 < σ) (hI : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ) * IAA (popMean (Q N))) atTop (𝓝 c))
    (hvarlim : ∀ g, Tendsto (fun N => popVar (Q N) g) atTop (𝓝 (σ ^ 2))) (hexcess : ∀ g, Tendsto (fun N => popExcess (Q N) g) atTop (𝓝 0))
    (n : ℕ → Cell → ℕ) (hN : ∀ N, ∑ g, n N g = N) (hn : ∀ g, Tendsto (fun N : ℕ => (n N g : ℝ) / N) atTop (𝓝 (cellProb (symP 0) g))) :
    (∀ᶠ N in atTop, ∫ s, dVar (1 / 2) (sampleVar s) ∂(sampleLaw (Q N) N)[|countsAre N (n N)] = IAA (popMean (Q N)) ^ 2 / 16) ∧
      Tendsto (fun N : ℕ => N * Var[fun s => dVar (1 / 2) (sampleVar s); (sampleLaw (Q N) N)[|countsAre N (n N)]]) atTop (𝓝 (16 * σ ^ 4)) ∧
      Tendsto (fun N : ℕ => (∫ s, dVar (1 / 2) (sampleVar s) ∂(sampleLaw (Q N) N)[|countsAre N (n N)]) ^ 2 /
        Var[fun s => dVar (1 / 2) (sampleVar s); (sampleLaw (Q N) N)[|countsAre N (n N)]]) atTop (𝓝 ((c / σ) ^ 4 / 4096)) := by
  have hcounts := eventually_channel_counts n hn
  have hmom :
      ∀ᶠ N in atTop,
        (∫ s, dVar (1 / 2) (sampleVar s)
          ∂(sampleLaw (Q N) N)[|countsAre N (n N)]) =
          IAA (popMean (Q N)) ^ 2 / 16 ∧
        Var[fun s => dVar (1 / 2) (sampleVar s);
          (sampleLaw (Q N) N)[|countsAre N (n N)]] =
          channelVariance (popVar (Q N)) (popExcess (Q N))
            (n N) channelWeight := by
    filter_upwards [hcounts] with N hc
    have hs := Sampling.variances_given_counts
      (channel_genotype_positive (hG N)) (hL4 N)
      (n N) hc (hN N) (fun _ => channelWeight)
    simp_rw [channelWeight_sum] at hs
    constructor
    · exact hs.2.1.trans
        (channel_population_identity (law N) (μ0 N) (x N)
          (σε2 N) (Q N) (hmean N) (hvar N))
    · simpa only [channelVariance] using hs.2.2
  have hlim := channel_analytic_limits
    (fun N => popVar (Q N)) (fun N => popExcess (Q N))
    (fun N => IAA (popMean (Q N))) n
    (fun _ => channelWeight) channelWeight
    c σ (16 * σ ^ 4) hσ hI hvarlim hexcess hn
    (fun _ => tendsto_const_nhds)
    (channelWeight_variance_constant σ) (by positivity)
  have halg :
      (c ^ 4 / 256) / (16 * σ ^ 4) = (c / σ) ^ 4 / 4096 := by
    field_simp [ne_of_gt hσ] <;> ring
  apply channel_transfer Q n
    (fun _ s => dVar (1 / 2) (sampleVar s))
    (fun N => IAA (popMean (Q N)))
    (fun N => channelVariance (popVar (Q N)) (popExcess (Q N))
      (n N) channelWeight)
    (16 * σ ^ 4) ((c / σ) ^ 4 / 4096) hmom hlim.1
  simpa only [halg] using hlim.2

/-- Theorem 5B(4), pooled baseline: if in addition the eight cells other than `(1, 1)` have equal variances for each `N`, the contrast of `s²₁₁` with the pooled
variance of the eight cells has the same mean `I_AA²/16`, its variance times `N` tends to `(32/3)σ⁴`, and its non-centrality tends to `3(c/σ)⁴/8192`. -/
theorem thm5B_pooled_channel_law_proof {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (law : ∀ N, ChromLaw (Ω N) (symP 0)) (μ0 : ℕ → ℝ) (x : ∀ N, Hap → Ω N → ℝ) (σε2 : ℕ → ℝ) (hσε : ∀ N, 0 ≤ σε2 N)
    (Q : ℕ → Measure Obs) [∀ N, IsProbabilityMeasure (Q N)] (hG : ∀ N, HasGenotypeLaw (Q N) (symP 0)) (hL4 : ∀ N, MemLp (fun o : Obs => o.2) 4 (Q N))
    (hmean : ∀ N, popMean (Q N) = cellMean (law N).ν (addValue (μ0 N) (x N))) (hvar : ∀ N, popVar (Q N) = cellVar (law N).ν (addValue (μ0 N) (x N)) (σε2 N))
    (hbase : ∀ N g, g ≠ (1, 1) → popVar (Q N) g = popVar (Q N) (0, 0))
    (c σ : ℝ) (hσ : 0 < σ) (hI : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ) * IAA (popMean (Q N))) atTop (𝓝 c))
    (hvarlim : ∀ g, Tendsto (fun N => popVar (Q N) g) atTop (𝓝 (σ ^ 2))) (hexcess : ∀ g, Tendsto (fun N => popExcess (Q N) g) atTop (𝓝 0))
    (n : ℕ → Cell → ℕ) (hN : ∀ N, ∑ g, n N g = N) (hn : ∀ g, Tendsto (fun N : ℕ => (n N g : ℝ) / N) atTop (𝓝 (cellProb (symP 0) g))) :
    (∀ᶠ N in atTop, ∫ s, (sampleVar s (1, 1) - pooledVar s) ∂(sampleLaw (Q N) N)[|countsAre N (n N)] = IAA (popMean (Q N)) ^ 2 / 16) ∧
      Tendsto (fun N : ℕ => N * Var[fun s => sampleVar s (1, 1) - pooledVar s; (sampleLaw (Q N) N)[|countsAre N (n N)]]) atTop (𝓝 (32 / 3 * σ ^ 4)) ∧
      Tendsto (fun N : ℕ => (∫ s, (sampleVar s (1, 1) - pooledVar s) ∂(sampleLaw (Q N) N)[|countsAre N (n N)]) ^ 2 /
        Var[fun s => sampleVar s (1, 1) - pooledVar s; (sampleLaw (Q N) N)[|countsAre N (n N)]]) atTop (𝓝 (3 * (c / σ) ^ 4 / 8192)) := by
  have hcounts := eventually_channel_counts n hn
  have hmom :
      ∀ᶠ N in atTop,
        (∫ s, (sampleVar s (1, 1) - pooledVar s)
          ∂(sampleLaw (Q N) N)[|countsAre N (n N)]) =
          IAA (popMean (Q N)) ^ 2 / 16 ∧
        Var[fun s => sampleVar s (1, 1) - pooledVar s;
          (sampleLaw (Q N) N)[|countsAre N (n N)]] =
          channelVariance (popVar (Q N)) (popExcess (Q N))
            (n N) (pooledWeight (n N)) := by
    filter_upwards [hcounts] with N hc
    have hs := Sampling.variances_given_counts
      (channel_genotype_positive (hG N)) (hL4 N)
      (n N) hc (hN N) pooledWeight
    simp_rw [pooledWeight_sample] at hs
    constructor
    · exact hs.2.1.trans
        ((pooledWeight_population (n N) hc (popVar (Q N)) (hbase N)).trans
          (channel_population_identity (law N) (μ0 N) (x N)
            (σε2 N) (Q N) (hmean N) (hvar N)))
    · simpa only [channelVariance] using hs.2.2
  have hlim := channel_analytic_limits
    (fun N => popVar (Q N)) (fun N => popExcess (Q N))
    (fun N => IAA (popMean (Q N))) n
    (fun N => pooledWeight (n N)) pooledLimitWeight
    c σ (32 / 3 * σ ^ 4) hσ hI hvarlim hexcess hn
    (pooledWeight_tendsto n hn)
    (pooledWeight_variance_constant σ) (by positivity)
  have halg :
      (c ^ 4 / 256) / (32 / 3 * σ ^ 4) =
        3 * (c / σ) ^ 4 / 8192 := by
    field_simp [ne_of_gt hσ] <;> ring
  apply channel_transfer Q n
    (fun _ s => sampleVar s (1, 1) - pooledVar s)
    (fun N => IAA (popMean (Q N)))
    (fun N => channelVariance (popVar (Q N)) (popExcess (Q N))
      (n N) (pooledWeight (n N)))
    (32 / 3 * σ ^ 4) (3 * (c / σ) ^ 4 / 8192) hmom hlim.1
  simpa only [halg] using hlim.2

end PhantomEpistasis
