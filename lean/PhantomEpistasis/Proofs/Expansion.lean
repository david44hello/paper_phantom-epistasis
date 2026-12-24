-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Proofs.CountLimits
public import PhantomEpistasis.Defs
import PhantomEpistasis.Proofs.Thm2
import PhantomEpistasis.Proofs.TraitMixtures
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The variance expansions of Theorems 5A and 5B -/

public noncomputable section

namespace PhantomEpistasis

open Finset Matrix MeasureTheory ProbabilityTheory Filter Topology Asymptotics

namespace Counts

open Sampling Likelihood

/-! ## The phenotype-noise part -/

theorem fifth_values (g : Cell) :
    (∀ t, fifth t g = 0) ∨ (∀ t, fifth t g = 1) ∨ (∀ t, fifth t g = -(t / 2)) ∨ ∀ t, fifth t g = -((1 - t) / 2) := by
  simp only [fifth_eq]
  rcases g with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [W5, Pi.single_apply] <;> grind

theorem fifth_bounds (g : Cell) {t τ : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (hτ : 0 ≤ τ ∧ τ ≤ 1) : fifth t g ^ 2 ≤ 1 ∧ |fifth t g ^ 2 - fifth τ g ^ 2| ≤ |t - τ| := by
  obtain ⟨t0, t1⟩ := ht
  obtain ⟨u0, u1⟩ := hτ
  rcases fifth_values g with h | h | h | h <;> rw [h, h]
  · simp
  · simp
  · refine ⟨by nlinarith, ?_⟩
    rw [show (-(t / 2)) ^ 2 - (-(τ / 2)) ^ 2 = (t - τ) * ((t + τ) / 4) by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  · refine ⟨by nlinarith, ?_⟩
    rw [show (-((1 - t) / 2)) ^ 2 - (-((1 - τ) / 2)) ^ 2 = (t - τ) * ((t + τ - 2) / 4) by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- The inverse frequency `x = 1/f ≤ M` is bounded unless `f` is far from `P`. -/
theorem inverse_square {P f x M : ℝ} (hP : 0 < P) (hf : 0 < f) (hx : x * f = 1) (hM : x ≤ M) : x ^ 2 ≤ 4 / P ^ 2 + 16 * M ^ 2 / P ^ 4 * (f - P) ^ 4 := by
  have hx0 : 0 < x := pos_of_mul_pos_left (by rw [hx]; exact one_pos) hf.le
  by_cases h : P / 2 ≤ f
  · have h1 : x * P ≤ 2 := by nlinarith
    have h2 : x ^ 2 ≤ 4 / P ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_pos hx0 hP]
    have h3 : 0 ≤ 16 * M ^ 2 / P ^ 4 * (f - P) ^ 4 := by positivity
    linarith
  · have h1 : P / 2 ≤ P - f := by linarith
    have h2 : (P / 2) ^ 4 ≤ (P - f) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
    have h3 : M ^ 2 ≤ 16 * M ^ 2 / P ^ 4 * (f - P) ^ 4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have e : (f - P) ^ 4 = (P - f) ^ 4 := by ring
      rw [e]
      calc M ^ 2 * P ^ 4 = 16 * M ^ 2 * (P / 2) ^ 4 := by ring
        _ ≤ _ := by gcongr
    have h4 : x ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hx0.le hM 2
    have h5 : 0 ≤ 4 / P ^ 2 := by positivity
    linarith

theorem term_bound {a b P f x w d : ℝ} (hP : 0 < P) (hf : 0 < f) (hx : x * f = 1) (hw : 0 < w) (hab : |a - b| ≤ |d|) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |a * x - b / P| ≤ x ^ 2 / w + w * (d ^ 2 + (f - P) ^ 2 / P ^ 2) := by
  have hx0 : 0 < x := pos_of_mul_pos_left (by rw [hx]; exact one_pos) hf.le
  have e : a * x - b / P = (a - b) * x - b * (x * ((f - P) / P)) := by
    field_simp
    linear_combination b * hx
  have h1 : |a * x - b / P| ≤ x * (|d| + |(f - P) / P|) := by
    rw [e]
    calc _ ≤ |(a - b) * x| + |b * (x * ((f - P) / P))| := abs_sub _ _
      _ = |a - b| * x + b * (x * |(f - P) / P|) := by rw [abs_mul, abs_mul, abs_mul, abs_of_pos hx0, abs_of_nonneg hb0]
      _ ≤ |d| * x + 1 * (x * |(f - P) / P|) := by gcongr
      _ = _ := by ring
  have h2 : x * (|d| + |(f - P) / P|) ≤ x ^ 2 / w + w * (|d| + |(f - P) / P|) ^ 2 / 4 := by
    generalize |d| + |(f - P) / P| = y
    have : x ^ 2 / w + w * y ^ 2 / 4 - x * y = (x - w * y / 2) ^ 2 / w := by field_simp; ring
    have : 0 ≤ (x - w * y / 2) ^ 2 / w := by positivity
    linarith
  have h3 : (|d| + |(f - P) / P|) ^ 2 ≤ 2 * (d ^ 2 + (f - P) ^ 2 / P ^ 2) := by
    rw [← div_pow, ← sq_abs d, ← sq_abs ((f - P) / P)]
    nlinarith [sq_nonneg (|d| - |(f - P) / P|)]
  have h4 : 0 ≤ d ^ 2 + (f - P) ^ 2 / P ^ 2 := by positivity
  refine h1.trans (h2.trans ?_)
  have h5 := mul_le_mul_of_nonneg_left h3 hw.le
  have h6 := mul_nonneg hw.le h4
  linarith

theorem integral_combination {R : Measure Obs} [IsProbabilityMeasure R] (hR : ∀ g, 0 < R.real {o | o.1 = g}) {N : ℕ} (f1 f2 f3 : (Cell → ℕ) → ℝ) (c0 c1 c2 c3 : ℝ) :
    ∫ s, (c0 + c1 * f1 (count s) + c2 * f2 (count s) + c3 * f3 (count s)) ∂(sampleLaw R N) =
      c0 + c1 * ∫ s, f1 (count s) ∂(sampleLaw R N) + c2 * ∫ s, f2 (count s) ∂(sampleLaw R N) + c3 * ∫ s, f3 (count s) ∂(sampleLaw R N) := by
  have hS := sample_probability (Q := R) (N := N)
  have ci (f : (Cell → ℕ) → ℝ) := integrable_counts (N := N) hR f
  rw [integral_add (ci fun n => c0 + c1 * f1 n + c2 * f2 n) (ci fun n => c3 * f3 n), integral_add (ci fun n => c0 + c1 * f1 n) (ci fun n => c2 * f2 n),
    integral_add (ci fun _ => c0) (ci fun n => c1 * f1 n), integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]

variable {Q : ℕ → Measure Obs} [∀ N, IsProbabilityMeasure (Q N)] {p : Hap → ℝ} {phat : (Cell → ℕ) → Hap → ℝ}

theorem term_limit (hp : InteriorSimplex p) (hG : ∀ N, HasGenotypeLaw (Q N) p) (hphat : ∀ n, IsMaxLikelihood n (phat n)) (v : ℝ) (g : Cell) :
    Tendsto (fun N : ℕ => ∫ s, N * (fifth (theta (phat (count s))) g ^ 2 * (v / count s g)) ∂(sampleLaw (Q N) N)[|filled N]) atTop
      (𝓝 (fifth (theta p) g ^ 2 * (v / cellProb p g))) := by
  obtain ⟨C, hC, herr⟩ := theta_error hp hphat
  have hP := cell_mass_pos hp g
  generalize hPdef : cellProb p g = P at hP ⊢
  let A := ∑ g, 1 / cellProb p g
  let c0 : ℕ → ℝ := fun N => |v| * (4 / P ^ 2) / Real.sqrt N
  let c1 : ℕ → ℝ := fun N => |v| * (16 * (N : ℝ) ^ 2 / P ^ 4) / Real.sqrt N
  let c2 : ℕ → ℝ := fun N => |v| * Real.sqrt N
  let c3 : ℕ → ℝ := fun N => |v| * Real.sqrt N / P ^ 2
  have k0 (N : ℕ) : 0 ≤ c0 N := by positivity
  have k1 (N : ℕ) : 0 ≤ c1 N := by positivity
  have k2 (N : ℕ) : 0 ≤ c2 N := by positivity
  have k3 (N : ℕ) : 0 ≤ c3 N := by positivity
  have pos (N : ℕ) (n : Cell → ℕ) : 0 ≤ c0 N + c1 N * dev p N n g ^ 4 + c2 N * (theta (phat n) - theta p) ^ 2 + c3 N * dev p N n g ^ 2 := by
    have := k0 N; have := k1 N; have := k2 N; have := k3 N
    positivity
  refine close_limit hp hG (fun N n => N * (fifth (theta (phat n)) g ^ 2 * (v / n g)))
    (fun N n => c0 N + c1 N * dev p N n g ^ 4 + c2 N * (theta (phat n) - theta p) ^ 2 + c3 N * dev p N n g ^ 2) _ (fun N hN s hs => ?_) (fun N _ s => pos N _) ?_
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hw : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
    have hn : (1 : ℝ) ≤ count s g := by exact_mod_cast hs g
    have hn0 : (0 : ℝ) < count s g := by linarith
    have hf : 0 < (count s g : ℝ) / N := by positivity
    have hx : (N : ℝ) / count s g * (count s g / N) = 1 := by field_simp
    have hM : (N : ℝ) / count s g ≤ N := div_le_self hN0.le hn
    have hd : dev p N (count s) g = count s g / N - P := by rw [dev, hPdef]
    obtain ⟨-, b2⟩ := fifth_bounds g (theta_unit (hphat (count s)).1) (theta_unit ⟨fun h => (hp.1 h).le, hp.2⟩)
    obtain ⟨b1, -⟩ := fifth_bounds g (theta_unit ⟨fun h => (hp.1 h).le, hp.2⟩) (theta_unit (hphat (count s)).1)
    have h1 := term_bound hP hf hx hw b2 (sq_nonneg _) b1
    have h2 := inverse_square hP hf hx hM
    have e : (N : ℝ) * (fifth (theta (phat (count s))) g ^ 2 * (v / count s g)) - fifth (theta p) g ^ 2 * (v / P) =
        v * (fifth (theta (phat (count s))) g ^ 2 * (N / count s g) - fifth (theta p) g ^ 2 / P) := by ring
    rw [e, abs_mul, hd]
    generalize (count s g : ℝ) / N = f at *
    generalize (N : ℝ) / count s g = x at *
    calc |v| * _ ≤ |v| * (x ^ 2 / Real.sqrt N + Real.sqrt N * ((theta (phat (count s)) - theta p) ^ 2 + (f - P) ^ 2 / P ^ 2)) := by gcongr
      _ ≤ |v| * ((4 / P ^ 2 + 16 * (N : ℝ) ^ 2 / P ^ 4 * (f - P) ^ 4) / Real.sqrt N + Real.sqrt N * ((theta (phat (count s)) - theta p) ^ 2 + (f - P) ^ 2 / P ^ 2)) := by gcongr
      _ = _ := by simp only [c0, c1, c2, c3]; ring
  · refine squeeze_zero' (Eventually.of_forall fun N => integral_nonneg fun s => pos N _) ?_ (over_sqrt (|v| * (4 / P ^ 2 + 64 / P ^ 4 + C * A + 1 / P ^ 2)))
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hR := cells_pos hp (hG N)
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hw : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
    obtain ⟨m2, m4⟩ := dev_moments hp (hG N) hN g
    have mt : ∫ s, (theta (phat (count s)) - theta p) ^ 2 ∂(sampleLaw (Q N) N) ≤ C * (A / N) := by
      refine (integral_mono (integrable_counts hR fun n => (theta (phat n) - theta p) ^ 2) (integrable_counts hR fun n => C * chiSq p fun g => (n g : ℝ) / N) (herr N hN)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (chiSq_moments hp (hG N) hN).1 hC
    rw [integral_combination hR (fun n => dev p N n g ^ 4) (fun n => (theta (phat n) - theta p) ^ 2) fun n => dev p N n g ^ 2]
    calc _ ≤ c0 N + c1 N * (4 / N ^ 2) + c2 N * (C * (A / N)) + c3 N * (1 / N) := by
          have := k1 N; have := k2 N; have := k3 N
          gcongr
      _ = |v| * (4 / P ^ 2 + 64 / P ^ 4 + C * A + 1 / P ^ 2) / Real.sqrt N := by
          simp only [c0, c1, c2, c3]
          have hr : (N : ℝ) = Real.sqrt N ^ 2 := (Real.sq_sqrt hN0.le).symm
          rw [hr]
          generalize Real.sqrt N = w at hw
          rw [Real.sqrt_sq hw.le]
          field_simp
          ring

/-- `N` times the conditional mean of `V_pheno(θ̂)` tends to `V_pheno(θ)` at the cell probabilities. -/
theorem noise_limit (hp : InteriorSimplex p) (hG : ∀ N, HasGenotypeLaw (Q N) p) (hphat : ∀ n, IsMaxLikelihood n (phat n)) (σ2 : Cell → ℝ) :
    Tendsto (fun N : ℕ => N * ∫ s, Vpheno σ2 (theta (phat (count s))) (fun g => count s g) ∂(sampleLaw (Q N) N)[|filled N]) atTop
      (𝓝 (Vpheno σ2 (theta p) (cellProb p))) := by
  rw [← fifth_square]
  refine (tendsto_finsetSum univ fun g _ => term_limit hp hG hphat (σ2 g) g).congr fun N => ?_
  have hR := cells_pos hp (hG N)
  rw [← integral_const_mul, ← integral_finsetSum _ fun g _ => conditional_integrable hR fun n => (N : ℝ) * (fifth (theta (phat n)) g ^ 2 * (σ2 g / n g))]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  rw [← fifth_square, mul_sum]

theorem little {f : ℕ → ℝ} (h : Tendsto (fun N : ℕ => (N : ℝ) * f N) atTop (𝓝 0)) : f =o[atTop] fun N : ℕ => (N : ℝ)⁻¹ := by
  refine (isLittleO_iff_tendsto' ?_).mpr (h.congr fun N => ?_)
  · filter_upwards [eventually_ge_atTop 1] with N hN h0
    exact absurd h0 (inv_ne_zero (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hN))
  · rw [div_inv_eq_mul, mul_comm]

theorem big {f : ℕ → ℝ} {c : ℝ} (h : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * f N) atTop (𝓝 c)) : f =O[atTop] fun N : ℕ => ((N : ℝ) ^ 2)⁻¹ := by
  refine isBigO_of_div_tendsto_nhds ?_ c (h.congr fun N => ?_)
  · filter_upwards [eventually_ge_atTop 1] with N hN h0
    exact absurd h0 (inv_ne_zero (pow_ne_zero 2 (by exact_mod_cast Nat.one_le_iff_ne_zero.mp hN)))
  · rw [Pi.div_apply, div_inv_eq_mul, mul_comm]

end Counts

open Counts Likelihood

theorem thm5A_theta_rate_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (phat : (Cell → ℕ) → Hap → ℝ) (hphat : ∀ n, IsMaxLikelihood n (phat n)) :
    ∃ C : ℝ, ∀ (Q : Measure Obs) [IsProbabilityMeasure Q], HasGenotypeLaw Q p → ∀ N : ℕ, 9 ≤ N →
      ∫ s, (theta (phat (count s)) - theta p) ^ 2 ∂(sampleLaw Q N)[|filled N] ≤ C / N := by
  obtain ⟨C, hC, herr⟩ := theta_error hp hphat
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * (4 * ∑ g, 1 / cellProb p g ^ 4))
  have hA : 0 ≤ ∑ g, 1 / cellProb p g := sum_nonneg fun g _ => (one_div_pos.mpr (cell_mass_pos hp g)).le
  refine ⟨2 * (C * ∑ g, 1 / cellProb p g) + M, fun Q _ hG N hN9 => ?_⟩
  have hN : 1 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hR := cells_pos hp hG
  have hP : IsProbabilityMeasure (sampleLaw Q N)[|filled N] := Sampling.conditional_probability (Sampling.filled_ne_zero hR hN9)
  have hS := sample_probability (Q := Q) (N := N)
  rw [add_div]
  by_cases hlarge : M ≤ N
  · have hq : 1 / 2 ≤ (sampleLaw Q N).real (filled N) := by
      have h1 := unfilled hp hG hN
      have h2 : (4 * ∑ g, 1 / cellProb p g ^ 4) / (N : ℝ) ^ 2 ≤ 1 / 2 := by
        have h3 : (M : ℝ) ≤ N := by exact_mod_cast hlarge
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hmean : ∫ s, (theta (phat (count s)) - theta p) ^ 2 ∂(sampleLaw Q N) ≤ C * ((∑ g, 1 / cellProb p g) / N) := by
      refine (integral_mono (integrable_counts hR fun n => (theta (phat n) - theta p) ^ 2) (integrable_counts hR fun n => C * chiSq p fun g => (n g : ℝ) / N) (herr N hN)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (chiSq_moments hp hG hN).1 hC
    have hset := setIntegral_le_integral (s := filled N) (integrable_counts hR fun n => (theta (phat n) - theta p) ^ 2) (Eventually.of_forall fun s => sq_nonneg _)
    rw [integral_cond_eq_aux]
    have hinv : ((sampleLaw Q N).real (filled N))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h0 : 0 ≤ ∫ s, (theta (phat (count s)) - theta p) ^ 2 ∂(sampleLaw Q N) := integral_nonneg fun s => sq_nonneg _
    have hfin : 0 ≤ (M : ℝ) / N := by positivity
    calc _ ≤ ((sampleLaw Q N).real (filled N))⁻¹ * ∫ s, (theta (phat (count s)) - theta p) ^ 2 ∂(sampleLaw Q N) :=
          mul_le_mul_of_nonneg_left hset (inv_nonneg.mpr measureReal_nonneg)
      _ ≤ 2 * (C * ((∑ g, 1 / cellProb p g) / N)) := mul_le_mul hinv hmean h0 (by norm_num)
      _ = 2 * (C * ∑ g, 1 / cellProb p g) / N := by ring
      _ ≤ _ := le_add_of_nonneg_right hfin
  · have h1 : ∫ s, (theta (phat (count s)) - theta p) ^ 2 ∂(sampleLaw Q N)[|filled N] ≤ 1 := by
      have hb := norm_integral_le_of_norm_le_const (μ := (sampleLaw Q N)[|filled N]) (f := fun s => (theta (phat (count s)) - theta p) ^ 2) (C := 1)
        (Eventually.of_forall fun s => by
          obtain ⟨a0, a1⟩ := theta_unit (hphat (count s)).1
          obtain ⟨b0, b1⟩ := theta_unit (r := p) ⟨fun h => (hp.1 h).le, hp.2⟩
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith)
      rw [probReal_univ, mul_one] at hb
      exact (le_abs_self _).trans hb
    have h2 : 1 ≤ (M : ℝ) / N := by
      rw [le_div_iff₀ hN0, one_mul]
      exact_mod_cast (not_le.mp hlarge).le
    have h3 : 0 ≤ 2 * (C * ∑ g, 1 / cellProb p g) / (N : ℝ) := by positivity
    linarith

theorem thm5A_expansion_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (Q : Measure Obs) [IsProbabilityMeasure Q] (hG : HasGenotypeLaw Q p)
    (hL2 : MemLp (fun o : Obs => o.2) 2 Q) (phat : (Cell → ℕ) → Hap → ℝ) (hphat : ∀ n, IsMaxLikelihood n (phat n)) :
    (fun N : ℕ => Var[fun s => W5 (theta (phat (count s))) (sampleMean s); (sampleLaw Q N)[|filled N]] -
        (Vpheno (popVar Q) (theta p) (fun g => N * cellProb p g) +
          IAA (popMean Q) ^ 2 / 4 * Var[fun s => theta (phat (count s)); (sampleLaw Q N)[|filled N]])) =o[atTop] fun N : ℕ => (N : ℝ)⁻¹ := by
  have h := noise_limit (Q := fun _ => Q) hp (fun _ => hG) hphat (popVar Q)
  refine little ((tendsto_sub_nhds_zero_iff.mpr h).congr' ?_)
  filter_upwards [eventually_ge_atTop 9] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h1 := (thm5A_exact_proof Q (cells_pos hp hG) hL2 N hN fun n => theta (phat n)).2
  have h2 : (N : ℝ) * Vpheno (popVar Q) (theta p) (fun g => N * cellProb p g) = Vpheno (popVar Q) (theta p) (cellProb p) := by
    simp only [← Sampling.fifth_square, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    have := (cell_mass_pos hp g).ne'
    field_simp
  rw [h1, ← h2]
  ring

theorem thm5A_fisher_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (Q : Measure Obs) [IsProbabilityMeasure Q] (hG : HasGenotypeLaw Q p)
    (phat : (Cell → ℕ) → Hap → ℝ) (hphat : ∀ n, IsMaxLikelihood n (phat n)) :
    (fisherInfo p).PosDef ∧
      (fun N : ℕ => Var[fun s => theta (phat (count s)); (sampleLaw Q N)[|filled N]] - gradient theta p ⬝ᵥ ((fisherInfo p)⁻¹ *ᵥ gradient theta p) / N)
        =o[atTop] fun N : ℕ => (N : ℝ)⁻¹ := by
  refine ⟨fisherInfo_posDef hp, little ((tendsto_sub_nhds_zero_iff.mpr (fisher_limit (Q := fun _ => Q) hp (fun _ => hG) hphat)).congr' ?_)⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hN
  rw [mul_sub, mul_div_cancel₀ _ hN0]

theorem thm5B_local_alternatives_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (δ σ : ℝ) (hσ : 0 < σ) (Q : ℕ → Measure Obs) [∀ N, IsProbabilityMeasure (Q N)]
    (hG : ∀ N, HasGenotypeLaw (Q N) p) (hL2 : ∀ N, MemLp (fun o : Obs => o.2) 2 (Q N)) (μ0 α1 α2 : ℕ → ℝ)
    (hmean : ∀ N : ℕ, popMean (Q N) = saturated (μ0 N) (α1 N) (α2 N) 0 0 (δ / Real.sqrt N) 0 0 0) (hvar : ∀ N g, popVar (Q N) g = σ ^ 2)
    (phat : (Cell → ℕ) → Hap → ℝ) (hphat : ∀ n, IsMaxLikelihood n (phat n)) :
    ((fun N : ℕ => IAA (popMean (Q N)) ^ 2 / 4 * Var[fun s => theta (phat (count s)); (sampleLaw (Q N) N)[|filled N]]) =O[atTop] fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) ∧
      Tendsto (fun N : ℕ => N * Var[fun s => W5 (theta (phat (count s))) (sampleMean s); (sampleLaw (Q N) N)[|filled N]]) atTop (𝓝 (σ ^ 2 * VphenoN p)) ∧
      Tendsto (fun N : ℕ => W5 (theta p) (popMean (Q N)) ^ 2 /
        Var[fun s => W5 (theta (phat (count s))) (sampleMean s); (sampleLaw (Q N) N)[|filled N]]) atTop (𝓝 ((δ / σ) ^ 2 * SW5 p)) := by
  have hfisher := fisher_limit hp hG hphat
  generalize gradient theta p ⬝ᵥ ((fisherInfo p)⁻¹ *ᵥ gradient theta p) = V at hfisher
  have hsq (N : ℕ) : (N : ℝ) * (δ / Real.sqrt N) ^ 2 = if N = 0 then 0 else δ ^ 2 := by
    split_ifs with h0
    · simp [h0]
    · have : (N : ℝ) ≠ 0 := by exact_mod_cast h0
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N), mul_div_cancel₀ _ this]
  have hI (N : ℕ) : IAA (popMean (Q N)) = 4 * (δ / Real.sqrt N) := by
    rw [hmean]
    simp [IAA, saturated]
    ring
  have hW (N : ℕ) : W5 (theta p) (popMean (Q N)) = δ / Real.sqrt N * (1 - 2 * theta p) := (thm2A_pure_proof p hp _ _ _ _ _ (hmean N)).2.2.2.2.2.1
  have hpart : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * (IAA (popMean (Q N)) ^ 2 / 4 * Var[fun s => theta (phat (count s)); (sampleLaw (Q N) N)[|filled N]])) atTop
      (𝓝 (4 * δ ^ 2 * V)) := by
    refine (hfisher.const_mul (4 * δ ^ 2)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h := hsq N
    rw [ite_eq_right (by omega)] at h
    rw [hI, ← h]
    ring
  have hnoise := noise_limit hp hG hphat fun _ => σ ^ 2
  have hv : Vpheno (fun _ => σ ^ 2) (theta p) (cellProb p) = σ ^ 2 * VphenoN p := by
    unfold Vpheno VphenoN
    ring
  rw [hv] at hnoise
  have hmain : Tendsto (fun N : ℕ => N * Var[fun s => W5 (theta (phat (count s))) (sampleMean s); (sampleLaw (Q N) N)[|filled N]]) atTop (𝓝 (σ ^ 2 * VphenoN p)) := by
    have hsum := hnoise.add (hpart.mul (over_nat 1))
    rw [mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 9] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [(thm5A_exact_proof (Q N) (cells_pos hp (hG N)) (hL2 N) N hN fun n => theta (phat n)).2, show popVar (Q N) = fun _ => σ ^ 2 from funext (hvar N)]
    field_simp
  have hVpos : 0 < VphenoN p := by
    have := cell_mass_pos hp
    unfold VphenoN
    have h1 := one_div_pos.mpr (this (1, 1)); have h2 := one_div_pos.mpr (this (0, 0)); have h3 := one_div_pos.mpr (this (2, 2))
    have h4 := one_div_pos.mpr (this (0, 2)); have h5 := one_div_pos.mpr (this (2, 0))
    positivity
  refine ⟨big hpart, hmain, ?_⟩
  have hquot := (tendsto_const_nhds (x := δ ^ 2 * (1 - 2 * theta p) ^ 2)).div hmain (by positivity)
  have e : δ ^ 2 * (1 - 2 * theta p) ^ 2 / (σ ^ 2 * VphenoN p) = (δ / σ) ^ 2 * SW5 p := by
    unfold SW5
    field_simp
  rw [e] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hN
  have h := hsq N
  rw [ite_eq_right (by omega)] at h
  change δ ^ 2 * (1 - 2 * theta p) ^ 2 / (N * Var[fun s => W5 (theta (phat (count s))) (sampleMean s); (sampleLaw (Q N) N)[|filled N]]) = _
  rw [hW, ← h, mul_assoc, mul_div_mul_left _ _ hN0, mul_pow]

end PhantomEpistasis
