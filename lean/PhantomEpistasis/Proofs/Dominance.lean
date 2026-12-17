-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs.Cone
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Conditional genetic means and the dominance invariants

The two chromosomes are sampled independently. Within a chromosome the untagged alleles
may be dependent. Each locus contributes a function affine in either allele separately.
-/

@[expose] public noncomputable section

namespace PhantomEpistasis

open Finset

variable {K : ℕ}

/-- The mean genetic value for an ordered diplotype with conditional allele frequencies `q`. -/
def domDiplotypeMean (μ0 : ℝ) (a d : Fin K → ℝ) (q : Fin K → Hap → ℝ) (h h' : Hap) : ℝ :=
  μ0 + ∑ k, (a k * (q k h + q k h') + d k * (q k h + q k h' - 2 * q k h * q k h'))

private theorem domDiplotypeMean_symm (μ0 : ℝ) (a d : Fin K → ℝ) (q : Fin K → Hap → ℝ)
    (h h' : Hap) : domDiplotypeMean μ0 a d q h h' = domDiplotypeMean μ0 a d q h' h := by
  unfold domDiplotypeMean
  congr 1
  refine sum_congr rfl fun k _ => ?_
  ring

section Conditioning

variable {p : Hap → ℝ} (hp : InteriorSimplex p) (law : ChromLaw (Fin K → Fin 2) p)

include hp

private theorem allele_moment (h : Hap) (k : Fin K) :
    ∑ ω, law.ν h ω * ((ω k).val : ℝ) = p h * condFreq law.ν p k h := by
  rw [condFreq, mul_div_cancel₀ _ (hp.1 h).ne']
  refine sum_congr rfl fun ω _ => ?_
  generalize ω k = b
  fin_cases b <;> simp

private theorem locus_moment (h h' : Hap) (k : Fin K) (a d : ℝ) :
    ∑ ω, ∑ ω', law.ν h ω * law.ν h' ω' *
        (a * (((ω k).val : ℝ) + (ω' k).val) +
          d * (if (ω k).val + (ω' k).val = 1 then 1 else 0)) =
      p h * p h' * (a * (condFreq law.ν p k h + condFreq law.ν p k h') +
        d * (condFreq law.ν p k h + condFreq law.ν p k h' -
          2 * condFreq law.ν p k h * condFreq law.ν p k h')) := by
  let g (x y : ℝ) := a * (x + y) + d * (x + y - 2 * x * y)
  have binary (x y : Fin 2) :
      a * ((x.val : ℝ) + y.val) + d * (if x.val + y.val = 1 then 1 else 0) =
        g x.val y.val := by
    fin_cases x <;> fin_cases y <;> simp [g, one_add_one_eq_two]
  have avg (t : Hap) (x : ℝ) :
      ∑ ω, law.ν t ω * g x (ω k).val = p t * g x (condFreq law.ν p k t) := by
    have affine (w y : ℝ) :
        w * g x y = w * ((a + d) * x) + w * y * (a + d - 2 * d * x) := by
      unfold g
      ring
    simp_rw [affine]
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, law.marg, allele_moment hp law]
  have symm (x y : ℝ) : g x y = g y x := by unfold g; ring
  simp_rw [binary, mul_assoc (law.ν h _) (law.ν h' _), ← mul_sum, avg]
  simp_rw [symm _ (condFreq law.ν p k h'), mul_left_comm (law.ν h _) (p h')]
  rw [← mul_sum, avg, symm, ← mul_assoc, mul_comm (p h') (p h)]

private theorem diplotype_moment (μ0 : ℝ) (a d : Fin K → ℝ) (h h' : Hap) :
    ∑ ω, ∑ ω', law.ν h ω * law.ν h' ω' * domValue μ0 a d h ω h' ω' =
      p h * p h' * domDiplotypeMean μ0 a d (fun k t => condFreq law.ν p k t) h h' := by
  have swap (F : (Fin K → Fin 2) → (Fin K → Fin 2) → Fin K → ℝ) :
      ∑ ω, ∑ ω', ∑ k, F ω ω' k = ∑ k, ∑ ω, ∑ ω', F ω ω' k := by
    rw [sum_comm (f := fun k ω => ∑ ω', F ω ω' k)]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [domValue, domDiplotypeMean, mul_add _ μ0, mul_sum]
  simp only [sum_add_distrib]
  congr 1
  · simp only [← sum_mul, ← mul_sum, law.marg]
  rw [swap]
  exact sum_congr rfl fun k _ => locus_moment hp law h h' k (a k) (d k)

private theorem domValue_condition (μ0 : ℝ) (a d : Fin K → ℝ)
    (E : Hap → Hap → Prop) [DecidableRel E] :
    condExp law.ν E (domValue μ0 a d) =
      (∑ h, ∑ h', if E h h' then
        p h * p h' * domDiplotypeMean μ0 a d (fun k t => condFreq law.ν p k t) h h' else 0) /
      (∑ h, ∑ h', if E h h' then p h * p h' else 0) := by
  unfold condExp probEv
  congr 1
  · refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h' _ => ?_
    by_cases he : E h h'
    · simp only [he, ↓reduceIte, diplotype_moment hp law]
    · simp [he]
  · refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h' _ => ?_
    by_cases he : E h h' <;> simp [he, ← mul_sum, ← sum_mul, law.marg]

/-- Conditioning the dominance model on an ordered diplotype only requires the individual
conditional allele frequencies. -/
theorem condExp_domValue_diplotype (μ0 : ℝ) (a d : Fin K → ℝ) (h h' : Hap) :
    condExp law.ν (fun t t' => t = h ∧ t' = h') (domValue μ0 a d) =
      domDiplotypeMean μ0 a d (fun k t => condFreq law.ν p k t) h h' := by
  rw [domValue_condition hp law]
  simp [ite_and, mul_div_cancel_left₀ _ (mul_pos (hp.1 h) (hp.1 h')).ne']

/-- The nine realized means, with the four corners first, then the four edges in the
order of the invariants, and finally the mixture of phases at the center. -/
theorem cellMean_domValue (μ0 : ℝ) (a d : Fin K → ℝ) :
    let μ := cellMean law.ν (domValue μ0 a d)
    let f := domDiplotypeMean μ0 a d (fun k t => condFreq law.ν p k t)
    μ (0, 0) = f (0, 0) (0, 0) ∧
    μ (0, 2) = f (0, 1) (0, 1) ∧
    μ (2, 0) = f (1, 0) (1, 0) ∧
    μ (2, 2) = f (1, 1) (1, 1) ∧
    μ (0, 1) = f (0, 0) (0, 1) ∧
    μ (1, 0) = f (0, 0) (1, 0) ∧
    μ (1, 2) = f (0, 1) (1, 1) ∧
    μ (2, 1) = f (1, 0) (1, 1) ∧
    μ (1, 1) = theta p * f (0, 0) (1, 1) + (1 - theta p) * f (0, 1) (1, 0) := by
  intro μ f
  have hf (h h' : Hap) : f h h' = f h' h := domDiplotypeMean_symm μ0 a d _ h h'
  have hμ (g : Cell) :
      μ g = (∑ h, ∑ h', if geno h h' = g then p h * p h' * f h h' else 0) /
        (∑ h, ∑ h', if geno h h' = g then p h * p h' else 0) :=
    domValue_condition hp law μ0 a d (fun h h' => geno h h' = g)
  have corner (h : Hap) : p h * p h * f h h / (p h * p h) = f h h :=
    mul_div_cancel_left₀ _ (mul_pos (hp.1 h) (hp.1 h)).ne'
  have edge (h h' : Hap) :
      (p h * p h' * f h h' + p h' * p h * f h' h) / (p h * p h' + p h' * p h) = f h h' := by
    rw [hf h' h, ← add_mul]
    exact mul_div_cancel_left₀ _ (add_pos (mul_pos (hp.1 h) (hp.1 h'))
      (mul_pos (hp.1 h') (hp.1 h))).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hμ] <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, geno]
  · exact corner _
  · exact corner _
  · exact corner _
  · exact corner _
  · exact edge _ _
  · exact edge _ _
  · exact edge _ _
  · exact edge _ _
  rw [hf (1, 1) (0, 0), hf (1, 0) (0, 1)]
  unfold theta
  have h00 := hp.1 (0, 0)
  have h01 := hp.1 (0, 1)
  have h10 := hp.1 (1, 0)
  have h11 := hp.1 (1, 1)
  field_simp
  ring

end Conditioning

/-! ## Invariants -/

/-- The contrast between a diplotype and its two homozygotes cancels every additive term. -/
private theorem dom_contrast (μ0 : ℝ) (a d : Fin K → ℝ) (q : Fin K → Hap → ℝ)
    (h h' : Hap) :
    2 * domDiplotypeMean μ0 a d q h h' - domDiplotypeMean μ0 a d q h h -
        domDiplotypeMean μ0 a d q h' h' =
      2 * ∑ k, d k * (q k h - q k h') ^ 2 := by
  have cancel (x y z : ℝ) : 2 * (μ0 + x) - (μ0 + y) - (μ0 + z) = 2 * x - y - z := by ring
  unfold domDiplotypeMean
  rw [cancel, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

private theorem dom_center_contrast (θ μ0 : ℝ) (a d : Fin K → ℝ) (q : Fin K → Hap → ℝ) :
    let f := domDiplotypeMean μ0 a d q
    θ * f (0, 0) (1, 1) + (1 - θ) * f (0, 1) (1, 0) -
        θ / 2 * (f (0, 0) (0, 0) + f (1, 1) (1, 1)) -
        (1 - θ) / 2 * (f (0, 1) (0, 1) + f (1, 0) (1, 0)) =
      ∑ k, d k * (θ * (q k (0, 0) - q k (1, 1)) ^ 2 +
        (1 - θ) * (q k (0, 1) - q k (1, 0)) ^ 2) := by
  have mix (x y u v s t : ℝ) :
      θ * x + (1 - θ) * y - θ / 2 * (u + v) - (1 - θ) / 2 * (s + t) =
      θ / 2 * (2 * x - u - v) + (1 - θ) / 2 * (2 * y - s - t) := by ring
  dsimp only
  rw [mix, dom_contrast, dom_contrast]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- The dominance invariants are weighted sums of squared frequency differences. -/
theorem thm4_W_dom_proof (p : Hap → ℝ) (hp : InteriorSimplex p) {K : ℕ}
    (law : ChromLaw (Fin K → Fin 2) p) (μ0 : ℝ) (a d : Fin K → ℝ) :
    Wvec (theta p) (cellMean law.ν (domValue μ0 a d)) =
      domW (theta p) (fun k h => condFreq law.ν p k h) d := by
  obtain ⟨h00, h02, h20, h22, h01, h10, h12, h21, h11⟩ := cellMean_domValue hp law μ0 a d
  simp only [Wvec, W1, W2, W3, W4, W5, h00, h02, h20, h22, h01, h10, h12, h21, h11,
    dom_contrast, dom_center_contrast, domW]

private theorem domW_euler_half (q : Fin K → Hap → ℝ) (d : Fin K → ℝ) :
    let w := domW (1 / 2) q d
    2 * (w 4 - (w 0 + w 1 + w 2 + w 3) / 4) =
      -4 * ∑ k, d k * ((q k (0, 0) + q k (1, 1)) / 2 - (q k (0, 1) + q k (1, 0)) / 2) ^ 2 := by
  dsimp [domW]
  simp only [div_eq_mul_inv, mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- At equal phase weights the adjusted contrast is a signed sum of squared differences
between diagonal midpoints. -/
theorem thm4_euler_half_proof (p : Hap → ℝ) (hp : InteriorSimplex p) (hθ : theta p = 1 / 2) {K : ℕ}
    (law : ChromLaw (Fin K → Fin 2) p) (μ0 : ℝ) (a d : Fin K → ℝ) :
    2 * W5tilde (1 / 2) (cellMean law.ν (domValue μ0 a d)) =
        -4 * ∑ k, d k * ((condFreq law.ν p k (0, 0) + condFreq law.ν p k (1, 1)) / 2 -
          (condFreq law.ν p k (0, 1) + condFreq law.ν p k (1, 0)) / 2) ^ 2 ∧
      ((∀ k, 0 ≤ d k) → 2 * W5tilde (1 / 2) (cellMean law.ν (domValue μ0 a d)) ≤ 0) ∧
      ((∀ k, d k ≤ 0) → 0 ≤ 2 * W5tilde (1 / 2) (cellMean law.ν (domValue μ0 a d))) := by
  have hW := thm4_W_dom_proof p hp law μ0 a d
  rw [hθ] at hW
  have he := domW_euler_half (fun k h => condFreq law.ν p k h) d
  rw [← hW] at he
  refine ⟨he, fun hd => le_of_eq_of_le he ?_, fun hd => le_of_le_of_eq ?_ he.symm⟩
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (sum_nonneg fun k _ => mul_nonneg (hd k) (sq_nonneg _))
  · exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (hd k) (sq_nonneg _))

end PhantomEpistasis
