-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.CountMoments
public import PhantomEpistasis.Proofs.Estimator
public import PhantomEpistasis.Proofs.FisherMatrix
public import Mathlib.Analysis.Asymptotics.Lemmas
import PhantomEpistasis.Proofs.TraitMixtures
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Limits of statistics of the genotype counts, given that no cell is empty

The laws `Q N` may change with the sample size, as long as their genotype law is that of the same `p`. -/

public noncomputable section

namespace PhantomEpistasis

open Finset Matrix MeasureTheory ProbabilityTheory Filter Topology Asymptotics

namespace Counts

open Sampling Likelihood

theorem over_sqrt (K : ℝ) : Tendsto (fun N : ℕ => K / Real.sqrt N) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem over_square (K : ℝ) : Tendsto (fun N : ℕ => K / (N : ℝ) ^ 2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)

theorem over_nat (K : ℝ) : Tendsto (fun N : ℕ => K / (N : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem conditional_integrable {R : Measure Obs} [IsProbabilityMeasure R] (hR : ∀ g, 0 < R.real {o | o.1 = g}) {N : ℕ} (f : (Cell → ℕ) → ℝ) :
    Integrable (fun s => f (count s)) (sampleLaw R N)[|filled N] := by
  rw [filled_eq]
  exact (expect hR {γ : Fin N → Cell | ∀ g, 1 ≤ tally γ g} (fun γ _ => f (tally γ)) fun γ => by
    have := cellsLaw_probability hR γ
    exact integrable_const _).1

theorem filled_measurable {N : ℕ} : MeasurableSet (filled N) := by
  rw [filled_eq]
  exact measurableSet_genotypes _

variable {Q : ℕ → Measure Obs} [∀ N, IsProbabilityMeasure (Q N)] {p : Hap → ℝ}

theorem filled_limit (hp : InteriorSimplex p) (hG : ∀ N, HasGenotypeLaw (Q N) p) : Tendsto (fun N => (sampleLaw (Q N) N).real (filled N)) atTop (𝓝 1) := by
  have h := (over_square (4 * ∑ g, 1 / cellProb p g ^ 4)).const_sub 1
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ (Eventually.of_forall fun N => ?_)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have := unfilled hp (hG N) hN
    linarith
  · have := sample_probability (Q := Q N) (N := N)
    exact measureReal_le_one

theorem filled_inverse (hp : InteriorSimplex p) (hG : ∀ N, HasGenotypeLaw (Q N) p) :
    Tendsto (fun N => ((sampleLaw (Q N) N).real (filled N))⁻¹) atTop (𝓝 1) := by
  have h := (filled_limit hp hG).inv₀ one_ne_zero
  rwa [inv_one] at h

/-- If a statistic is close to `c` on the filled samples, up to a term whose mean tends to `0`, then its conditional mean tends to `c`. -/
theorem close_limit (hp : InteriorSimplex p) (hG : ∀ N, HasGenotypeLaw (Q N) p) (u h : ℕ → (Cell → ℕ) → ℝ) (c : ℝ)
    (bound : ∀ N, 1 ≤ N → ∀ s : Fin N → Obs, s ∈ filled N → |u N (count s) - c| ≤ h N (count s)) (hpos : ∀ N, 1 ≤ N → ∀ s : Fin N → Obs, 0 ≤ h N (count s))
    (lim : Tendsto (fun N => ∫ s, h N (count s) ∂(sampleLaw (Q N) N)) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ s, u N (count s) ∂(sampleLaw (Q N) N)[|filled N]) atTop (𝓝 c) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hT := (filled_inverse hp hG).mul lim
  rw [mul_zero] at hT
  refine squeeze_zero_norm' ?_ hT
  filter_upwards [eventually_ge_atTop 9] with N hN
  have hN1 : 1 ≤ N := by omega
  have hR := cells_pos hp (hG N)
  have hP : IsProbabilityMeasure (sampleLaw (Q N) N)[|filled N] := conditional_probability (filled_ne_zero hR hN)
  have hS := sample_probability (Q := Q N) (N := N)
  have e : ∫ s, u N (count s) ∂(sampleLaw (Q N) N)[|filled N] - c = ∫ s, (u N (count s) - c) ∂(sampleLaw (Q N) N)[|filled N] := by
    rw [integral_sub (conditional_integrable hR (u N)) (integrable_const c), integral_const, probReal_univ, one_smul]
  rw [e]
  refine (norm_integral_le_of_norm_le (conditional_integrable hR (h N)) ?_).trans ?_
  · filter_upwards [ae_cond_mem filled_measurable] with s hs
    exact bound N hN1 s hs
  · rw [integral_cond_eq_aux]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
    exact setIntegral_le_integral (integrable_counts hR (h N)) (Eventually.of_forall fun s => hpos N hN1 s)

/-- The empty cells do not matter for the limit of the mean of a statistic that is at most `K N` with `K N = o(N²)`. -/
theorem drop_limit (hp : InteriorSimplex p) (hG : ∀ N, HasGenotypeLaw (Q N) p) (u : ℕ → (Cell → ℕ) → ℝ) (K : ℕ → ℝ) (c : ℝ)
    (bound : ∀ N, 1 ≤ N → ∀ s : Fin N → Obs, |u N (count s)| ≤ K N) (hK : Tendsto (fun N : ℕ => K N / (N : ℝ) ^ 2) atTop (𝓝 0)) (hK0 : ∀ N, 0 ≤ K N)
    (lim : Tendsto (fun N => ∫ s, u N (count s) ∂(sampleLaw (Q N) N)) atTop (𝓝 c)) :
    Tendsto (fun N => ∫ s, u N (count s) ∂(sampleLaw (Q N) N)[|filled N]) atTop (𝓝 c) := by
  have hrest : Tendsto (fun N => ∫ s in (filled N)ᶜ, u N (count s) ∂(sampleLaw (Q N) N)) atTop (𝓝 0) := by
    have h1 := hK.mul_const (4 * ∑ g, 1 / cellProb p g ^ 4)
    rw [zero_mul] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hS := sample_probability (Q := Q N) (N := N)
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun s _ => bound N hN s).trans ?_
    rw [probReal_compl_eq_one_sub filled_measurable]
    calc K N * _ ≤ K N * ((4 * ∑ g, 1 / cellProb p g ^ 4) / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (unfilled hp (hG N) hN) (hK0 N)
      _ = _ := by ring
  have hT := (filled_inverse hp hG).mul (lim.sub hrest)
  rw [one_mul, sub_zero] at hT
  refine hT.congr fun N => ?_
  have hR := cells_pos hp (hG N)
  rw [integral_cond_eq_aux, ← integral_add_compl filled_measurable (integrable_counts hR (u N)), add_sub_cancel_right]

/-! ## The error of the estimate of `θ` -/

variable {phat : (Cell → ℕ) → Hap → ℝ}

theorem theta_error (hp : InteriorSimplex p) (hphat : ∀ n, IsMaxLikelihood n (phat n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s : Fin N → Obs, (theta (phat (count s)) - theta p) ^ 2 ≤ C * chiSq p fun g => (count s g : ℝ) / N := by
  refine ⟨16 / (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) ^ 2, by positivity, fun N hN s => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := theta_lipschitz (hphat (count s)).1 hp
  have h2 := max_distance (hphat (count s)) hp hN0 (count_sum s)
  have a0 := hp.1 (0, 0); have a1 := hp.1 (0, 1); have a2 := hp.1 (1, 0); have a3 := hp.1 (1, 1)
  refine h1.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem theta_unit {r : Hap → ℝ} (hr : Simplex r) : 0 ≤ theta r ∧ theta r ≤ 1 := by
  have h1 := mul_nonneg (hr.1 (0, 0)) (hr.1 (1, 1))
  have h2 := mul_nonneg (hr.1 (0, 1)) (hr.1 (1, 0))
  exact ⟨div_nonneg h1 (add_nonneg h1 h2), div_le_one_of_le₀ (by linarith) (add_nonneg h1 h2)⟩

/-- The first-order term of the estimate. -/
@[expose] def linear (p : Hap → ℝ) (N : ℕ) (n : Cell → ℕ) : ℝ := ∑ g, influence p g * dev p N n g

theorem linear_moments (hp : InteriorSimplex p) {R : Measure Obs} [IsProbabilityMeasure R] (hG : HasGenotypeLaw R p) {N : ℕ} (hN : 1 ≤ N) :
    ∫ s, linear p N (count s) ∂(sampleLaw R N) = 0 ∧
      ∫ s, linear p N (count s) ^ 2 ∂(sampleLaw R N) = (gradient theta p ⬝ᵥ ((fisherInfo p)⁻¹ *ᵥ gradient theta p)) / N := by
  obtain ⟨h0, h2⟩ := influence_moments hp
  obtain ⟨m1, m2, _⟩ := average_moments (N := N) hG (influence p) h0 hN
  unfold linear
  simp_rw [dev_average hp hN _ (influence p) h0]
  exact ⟨m1, by rw [m2, h2]⟩

theorem linear_bound (hp : InteriorSimplex p) {N : ℕ} (hN : 1 ≤ N) (s : Fin N → Obs) : |linear p N (count s)| ≤ ∑ g, |influence p g| := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  have h1 : (count s g : ℝ) ≤ N := by
    rw [← count_sum s]
    exact single_le_sum (f := fun g => (count s g : ℝ)) (fun h _ => Nat.cast_nonneg _) (mem_univ g)
  have h2 : (count s g : ℝ) / N ≤ 1 := (div_le_one hN0).mpr h1
  have h3 : 0 ≤ (count s g : ℝ) / N := by positivity
  have h4 := cell_mass_pos hp g
  have h5 := prob_le_one hp g
  rw [dev, abs_le]
  constructor <;> linarith

/-- An error `t = L + R` with a small remainder: the squares differ by `√N` times small terms. -/
theorem square_split {t L R c w : ℝ} (hw : 1 ≤ w) (ht : t = L + R) (hR : |R| ≤ c) : |w ^ 2 * t ^ 2 - w ^ 2 * L ^ 2| ≤ w * L ^ 2 + 2 * w ^ 3 * c ^ 2 := by
  have h1 : R ^ 2 ≤ c ^ 2 := sq_le_sq' (abs_le.mp hR).1 (abs_le.mp hR).2
  have h0 := sq_nonneg R
  have e : w ^ 2 * t ^ 2 - w ^ 2 * L ^ 2 = w * (2 * L * (w * R)) + w ^ 2 * R ^ 2 := by rw [ht]; ring
  have h2 : |2 * L * (w * R)| ≤ L ^ 2 + w ^ 2 * R ^ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg (L + w * R)], by nlinarith [sq_nonneg (L - w * R)]⟩
  have h3 : w ^ 2 * R ^ 2 ≤ w ^ 3 * R ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw (by norm_num)) h0
  have h4 : w ^ 3 * R ^ 2 ≤ w ^ 3 * c ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hw0 : 0 ≤ w := by linarith
  rw [e]
  calc _ ≤ |w * (2 * L * (w * R))| + |w ^ 2 * R ^ 2| := abs_add_le _ _
    _ ≤ w * (L ^ 2 + w ^ 2 * R ^ 2) + w ^ 2 * R ^ 2 := by
      rw [abs_mul, abs_of_nonneg hw0, abs_of_nonneg (by positivity : 0 ≤ w ^ 2 * R ^ 2)]
      gcongr
    _ ≤ _ := by nlinarith

/-- `N Var(θ̂)` tends to the Fisher expression. -/
theorem fisher_limit (hp : InteriorSimplex p) (hG : ∀ N, HasGenotypeLaw (Q N) p) (hphat : ∀ n, IsMaxLikelihood n (phat n)) :
    Tendsto (fun N : ℕ => N * Var[fun s => theta (phat (count s)); (sampleLaw (Q N) N)[|filled N]]) atTop
      (𝓝 (gradient theta p ⬝ᵥ ((fisherInfo p)⁻¹ *ᵥ gradient theta p))) := by
  obtain ⟨C, hC, hfirst⟩ := first_order p hp
  generalize hV : gradient theta p ⬝ᵥ ((fisherInfo p)⁻¹ *ᵥ gradient theta p) = V
  let A := ∑ g, 1 / cellProb p g
  let B := 36 * ∑ g, 1 / cellProb p g ^ 2
  let K := ∑ g, |influence p g|
  have hK : 0 ≤ K := sum_nonneg fun g _ => abs_nonneg _
  let t : ℕ → (Cell → ℕ) → ℝ := fun _ n => theta (phat n) - theta p
  let χ : ℕ → (Cell → ℕ) → ℝ := fun N n => chiSq p fun g => (n g : ℝ) / N
  have hχ (N : ℕ) (n : Cell → ℕ) : 0 ≤ χ N n := chiSq_nonneg hp _
  have hR (N : ℕ) := cells_pos hp (hG N)
  have rem (N : ℕ) (_ : 1 ≤ N) (s : Fin N → Obs) (hs : s ∈ filled N) : |t N (count s) - linear p N (count s)| ≤ C * χ N (count s) :=
    hfirst (count s) (phat (count s)) N hs (hphat _) (count_sum s)
  have root (N : ℕ) : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  have root1 (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  -- the mean of the squared linear part
  have s1 : Tendsto (fun N => ∫ s, ((N : ℝ) * linear p N (count s) ^ 2) ∂(sampleLaw (Q N) N)[|filled N]) atTop (𝓝 V) := by
    refine drop_limit hp hG (fun N n => (N : ℝ) * linear p N n ^ 2) (fun N => N * K ^ 2) V (fun N hN s => ?_) ?_ (fun N => by positivity) ?_
    · rw [abs_of_nonneg (by positivity)]
      have h := linear_bound hp hN s
      have h' : linear p N (count s) ^ 2 ≤ K ^ 2 := sq_le_sq' (by linarith [(abs_le.mp h).1]) (abs_le.mp h).2
      gcongr
    · refine (over_nat (K ^ 2)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hN
      field_simp
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hN
      rw [integral_const_mul, (linear_moments hp (hG N) hN).2, hV]
      field_simp
  -- the difference of the squares
  have s2 : Tendsto (fun N => ∫ s, ((N : ℝ) * t N (count s) ^ 2 - N * linear p N (count s) ^ 2) ∂(sampleLaw (Q N) N)[|filled N]) atTop (𝓝 0) := by
    refine close_limit hp hG (fun N n => (N : ℝ) * t N n ^ 2 - N * linear p N n ^ 2) (fun N n => Real.sqrt N * linear p N n ^ 2 + 2 * Real.sqrt N ^ 3 * (C * χ N n) ^ 2) 0 (fun N hN s hs => ?_) (fun N _ s => by positivity) ?_
    · have h := square_split (root1 N hN) (show t N (count s) = linear p N (count s) + (t N (count s) - linear p N (count s)) by ring) (rem N hN s hs)
      rw [root] at h
      rw [sub_zero]
      exact h
    · refine squeeze_zero' (Eventually.of_forall fun N => integral_nonneg fun s => by positivity) ?_ (over_sqrt (V + 2 * C ^ 2 * B))
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hw : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
      have i1 := integrable_counts (N := N) (hR N) fun n => Real.sqrt N * linear p N n ^ 2
      have i2 := integrable_counts (N := N) (hR N) fun n => 2 * Real.sqrt N ^ 3 * (C * χ N n) ^ 2
      rw [integral_add i1 i2, integral_const_mul, (linear_moments hp (hG N) hN).2, hV]
      have e2 : ∫ s, 2 * Real.sqrt N ^ 3 * (C * χ N (count s)) ^ 2 ∂(sampleLaw (Q N) N) = 2 * Real.sqrt N ^ 3 * C ^ 2 * ∫ s, χ N (count s) ^ 2 ∂(sampleLaw (Q N) N) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun s => by simp only; ring)
      have h3 : ∫ s, χ N (count s) ^ 2 ∂(sampleLaw (Q N) N) ≤ B / N ^ 2 := (chiSq_moments hp (hG N) hN).2
      rw [e2]
      calc _ ≤ Real.sqrt N * (V / N) + 2 * Real.sqrt N ^ 3 * C ^ 2 * (B / N ^ 2) := by gcongr
        _ = (V + 2 * C ^ 2 * B) / Real.sqrt N := by
          rw [← root N]
          generalize Real.sqrt N = w at hw
          rw [Real.sqrt_sq hw.le]
          field_simp
  -- the mean
  have s3 : Tendsto (fun N => ∫ s, (Real.sqrt N * linear p N (count s)) ∂(sampleLaw (Q N) N)[|filled N]) atTop (𝓝 0) := by
    refine drop_limit hp hG (fun N n => Real.sqrt N * linear p N n) (fun N => Real.sqrt N * K) 0 (fun N hN s => ?_) ?_ (fun N => by positivity) ?_
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (linear_bound hp hN s) (Real.sqrt_nonneg _)
    · refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ (over_sqrt K)
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hw := root1 N hN
      have hw0 : 0 < Real.sqrt N := by linarith
      rw [← root N]
      generalize Real.sqrt N = w at hw hw0
      rw [Real.sqrt_sq hw0.le, div_le_div_iff₀ (by positivity) hw0]
      have : w ^ 2 ≤ (w ^ 2) ^ 2 := by nlinarith [sq_nonneg (w ^ 2 - 1), one_le_pow₀ hw (n := 2)]
      nlinarith
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [integral_const_mul, (linear_moments hp (hG N) hN).1, mul_zero]
  have s4 : Tendsto (fun N => ∫ s, (Real.sqrt N * t N (count s) - Real.sqrt N * linear p N (count s)) ∂(sampleLaw (Q N) N)[|filled N]) atTop (𝓝 0) := by
    refine close_limit hp hG (fun N n => Real.sqrt N * t N n - Real.sqrt N * linear p N n) (fun N n => Real.sqrt N * (C * χ N n)) 0 (fun N hN s hs => ?_) (fun N _ s => mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hC (hχ _ _))) ?_
    · rw [sub_zero, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (rem N hN s hs) (Real.sqrt_nonneg _)
    · refine squeeze_zero' (Eventually.of_forall fun N => integral_nonneg fun s => mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hC (hχ _ _))) ?_ (over_sqrt (C * A))
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hw : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
      have h3 : ∫ s, χ N (count s) ∂(sampleLaw (Q N) N) ≤ A / N := (chiSq_moments hp (hG N) hN).1
      rw [integral_const_mul, integral_const_mul]
      calc _ ≤ Real.sqrt N * (C * (A / N)) := by gcongr
        _ = C * A / Real.sqrt N := by
          rw [← root N]
          generalize Real.sqrt N = w at hw
          rw [Real.sqrt_sq hw.le]
          field_simp
  have hT := (s1.add s2).sub ((s3.add s4).pow 2)
  rw [add_zero, add_zero, zero_pow two_ne_zero, sub_zero] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_ge_atTop 9] with N hN
  have hP : IsProbabilityMeasure (sampleLaw (Q N) N)[|filled N] := conditional_probability (filled_ne_zero (hR N) hN)
  have ci (f : (Cell → ℕ) → ℝ) := conditional_integrable (N := N) (hR N) f
  have lp : MemLp (fun s => t N (count s)) 2 (sampleLaw (Q N) N)[|filled N] :=
    (memLp_two_iff_integrable_sq (ci (t N)).aestronglyMeasurable).mpr (ci fun n => t N n ^ 2)
  have hv : Var[fun s => theta (phat (count s)); (sampleLaw (Q N) N)[|filled N]] = Var[fun s => t N (count s); (sampleLaw (Q N) N)[|filled N]] :=
    (variance_sub_const (ci fun n => theta (phat n)).aestronglyMeasurable (theta p)).symm
  have e1 := integral_add (ci fun n => (N : ℝ) * linear p N n ^ 2) (ci fun n => (N : ℝ) * t N n ^ 2 - N * linear p N n ^ 2)
  have e2 := integral_add (ci fun n => Real.sqrt N * linear p N n) (ci fun n => Real.sqrt N * t N n - Real.sqrt N * linear p N n)
  simp only [add_sub_cancel] at e1 e2
  rw [← e1, ← e2, integral_const_mul, integral_const_mul, hv, variance_eq_sub lp, mul_pow, root]
  simp only [Pi.pow_apply]
  ring

end Counts

end PhantomEpistasis
