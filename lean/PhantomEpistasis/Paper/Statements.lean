-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs.Model
public import PhantomEpistasis.Defs.Population
public import PhantomEpistasis.Defs.Cone
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Real
public import PhantomEpistasis.Proofs.Checkerboard
public import PhantomEpistasis.Proofs.AdditivePower
public import PhantomEpistasis.Proofs.Boundary
public import PhantomEpistasis.Proofs.Separation
public import PhantomEpistasis.Proofs.Ancestry
public import PhantomEpistasis.Proofs.Dominance
public import PhantomEpistasis.Proofs.Gram
public import PhantomEpistasis.Proofs.Symmetric
public import PhantomEpistasis.Proofs.Mixed
public import PhantomEpistasis.Proofs.Bernoulli
public import PhantomEpistasis.Proofs.Realize
public import PhantomEpistasis.Proofs.CellMeans
public import PhantomEpistasis.Proofs.Thm1
public import PhantomEpistasis.Proofs.Thm3Algebra
public import PhantomEpistasis.Proofs.Thm2
public import PhantomEpistasis.Proofs.Phase
public import PhantomEpistasis.Proofs.SecondMoment
public import PhantomEpistasis.Proofs.Unique

/-!
# Statements: "Phantom epistasis" — the mathematical theory (§2, Theorems 1–6)

One theorem per formalized claim, named by the paper's theorem and part. The model is the paper's
two-locus diploid model in finite form (`Defs/Model.lean`): two i.i.d. chromosomes, each with a tag
haplotype and a finite untagged state, so every conditional mean and variance is a finite sum.
The paper's simulations and data analyses (§3–§7) are not mathematical claims of the theory.
-/

@[expose] public section

namespace PhantomEpistasis

open Finset Matrix

/-! ## §2.1 Setup -/

/-- Paper §2.1, eqs. (theta) and (one-minus-2theta): `θ` is the cis-phase probability of double
heterozygotes under two-locus HWE, `θ ∈ (0, 1)`, and `1 − 2θ = −D / (p₀₀p₁₁ + p₀₁p₁₀)`. -/
theorem setup_theta (p : Hap → ℝ) (hp : InteriorSimplex p) :
    probEv (tagLaw p) IsCis / probEv (tagLaw p) (fun h h' => geno h h' = (1, 1)) = theta p ∧
      0 < theta p ∧ theta p < 1 ∧
      1 - 2 * theta p = -LD p / (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) :=
  setup_theta_proof p hp

/-! ## Theorem 1 -/

/-- Paper Theorem 1, proof: the nine cell means of a chromosome-local additive model
`Y = μ₀ + x⁽¹⁾ + x⁽²⁾ + ε` are `2a_h` at the corners, `a_h + a_{h'}` on the edges and the phase
average `θ(a₀₀ + a₁₁) + (1 − θ)(a₀₁ + a₁₀)` at `(1,1)`, where `a_h = μ₀/2 + E[x | h]`. -/
theorem thm1_cell_means (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω]
    (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (a : Hap → ℝ)
    (ha : ∀ h, a h = μ0 / 2 + (∑ ω, law.ν h ω * x h ω) / p h) (μ : Cell → ℝ)
    (hμ : μ = cellMean law.ν (addValue μ0 x)) :
    μ (0, 0) = 2 * a (0, 0) ∧ μ (0, 1) = a (0, 0) + a (0, 1) ∧ μ (0, 2) = 2 * a (0, 1) ∧
      μ (1, 0) = a (0, 0) + a (1, 0) ∧
      μ (1, 1) = theta p * (a (0, 0) + a (1, 1)) + (1 - theta p) * (a (0, 1) + a (1, 0)) ∧
      μ (1, 2) = a (0, 1) + a (1, 1) ∧ μ (2, 0) = 2 * a (1, 0) ∧
      μ (2, 1) = a (1, 0) + a (1, 1) ∧ μ (2, 2) = 2 * a (1, 1) :=
  thm1_cell_means_proof p hp law μ0 x a ha μ hμ

/-- Paper Theorem 1(1): a nine-genotype mean vector arises from some chromosome-local untagged
additive architecture (`K ≥ 1` binary untagged variants, any chromosome law with tag marginal `p`)
if and only if it lies in `L_add(θ)`. -/
theorem thm1_exact_subspace (p : Hap → ℝ) (hp : InteriorSimplex p) (μ : Cell → ℝ) :
    (∃ K : ℕ, 1 ≤ K ∧ ∃ (law : ChromLaw (Fin K → Fin 2) p) (μ0 : ℝ) (β : Fin K → ℝ),
      cellMean law.ν (addValue μ0 (untaggedAdd β)) = μ) ↔ μ ∈ Ladd (theta p) :=
  thm1_exact_subspace_proof p hp μ

/-- Paper Theorem 1(1): `L_add(θ)` is four-dimensional. -/
theorem thm1_dim (θ : ℝ) : Module.finrank ℝ (Ladd θ) = 4 :=
  thm1_dim_proof θ

/-- The independent-Bernoulli chromosome law is a chromosome law with tag marginal `p` and
conditional allele frequencies `q` (used by Theorem 1(2) and Theorem 4). -/
theorem bernoulliLaw_spec (p : Hap → ℝ) (hp : ∀ h, 0 ≤ p h) {K : ℕ} (q : Fin K → Hap → ℝ)
    (hq : ∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) :
    (∀ h ω, 0 ≤ bernoulliLaw p q h ω) ∧ (∀ h, ∑ ω, bernoulliLaw p q h ω = p h) ∧
      ∀ k h, 0 < p h → condFreq (bernoulliLaw p q) p k h = q k h :=
  bernoulliLaw_spec_proof p hp q hq

/-- Paper Theorem 1(2): every `μ ∈ L_add(θ)` is realized by a single binary untagged additive
variant (`K = 1`) with `β_U ≥ 0` and `q_h ∈ [0, 1]`. -/
theorem thm1_single_variant (p : Hap → ℝ) (hp : InteriorSimplex p) (μ : Cell → ℝ)
    (hμ : μ ∈ Ladd (theta p)) :
    ∃ (μ0 βU : ℝ) (q : Hap → ℝ), 0 ≤ βU ∧ (∀ h, 0 ≤ q h ∧ q h ≤ 1) ∧
      cellMean (bernoulliLaw p (fun _ : Fin 1 => q))
        (addValue μ0 (untaggedAdd (fun _ : Fin 1 => βU))) = μ :=
  thm1_single_variant_proof p hp μ hμ

/-- Paper Theorem 1(3): a cis-only (haplotype-additive) model `Y = ∑_h c_h n_h + ε` has diplotype
means `c_h + c_{h'}`, its cell means lie in `L_add(θ)`, and `I_AA = 2(c₀₀ + c₁₁ − c₀₁ − c₁₀)`. -/
theorem thm1_cis_only (p : Hap → ℝ) (hp : InteriorSimplex p) (c : Hap → ℝ) :
    (∀ h h', condExp (tagLaw p) (fun a b => a = h ∧ b = h') (addValue 0 (fun h _ => c h)) =
        c h + c h') ∧
      cellMean (tagLaw p) (addValue 0 (fun h _ => c h)) ∈ Ladd (theta p) ∧
      IAA (cellMean (tagLaw p) (addValue 0 (fun h _ => c h))) =
        2 * (c (0, 0) + c (1, 1) - c (0, 1) - c (1, 0)) :=
  thm1_cis_only_proof p hp c

/-- Paper Theorem 1(3): the cis-only model shares its ordered-diplotype means with the single binary
untagged additive variant `μ₀ = 2c_min`, `β_U = c_max − c_min`, `q_h = (c_h − c_min)/(c_max − c_min)`
whenever `c_max > c_min`. -/
theorem thm1_cis_single_variant (p : Hap → ℝ) (hp : InteriorSimplex p) (c : Hap → ℝ)
    (cmin cmax : ℝ) (hmin : IsLeast (Set.range c) cmin) (hmax : IsGreatest (Set.range c) cmax)
    (hlt : cmin < cmax) :
    (∀ h, 0 ≤ (c h - cmin) / (cmax - cmin) ∧ (c h - cmin) / (cmax - cmin) ≤ 1) ∧
      ∀ h h', condExp (bernoulliLaw p (fun _ : Fin 1 => fun k => (c k - cmin) / (cmax - cmin)))
        (fun a b => a = h ∧ b = h')
        (addValue (2 * cmin) (untaggedAdd (fun _ : Fin 1 => cmax - cmin))) = c h + c h' :=
  thm1_cis_single_variant_proof p hp c cmin cmax hmin hmax hlt

/-- Paper Theorem 1(3): the cis-product interaction `β(b₁⁽¹⁾b₂⁽¹⁾ + b₁⁽²⁾b₂⁽²⁾)` equals, diplotype by
diplotype, the mean of a single untagged additive allele confined to haplotype `11`
(`q₁₁ = 1`, `q₀₀ = q₀₁ = q₁₀ = 0`). -/
theorem thm1_cis_product (p : Hap → ℝ) (hp : InteriorSimplex p) (β : ℝ) (h h' : Hap) :
    condExp (bernoulliLaw p (fun _ : Fin 1 => hapVec 0 0 0 1)) (fun a b => a = h ∧ b = h')
        (addValue 0 (untaggedAdd (fun _ : Fin 1 => β))) =
      β * ((h.1.val : ℝ) * h.2.val + (h'.1.val : ℝ) * h'.2.val) :=
  thm1_cis_product_proof p hp β h h'

/-- Paper Theorem 1(3), last sentence: on `L_add(θ)`, `I_AA` takes arbitrary real values. -/
theorem thm1_IAA_arbitrary (θ t : ℝ) : ∃ μ ∈ Ladd θ, IAA μ = t :=
  thm1_IAA_arbitrary_proof θ t

/-! ## Theorem 2A -/

/-- Paper Theorem 2A, eq. (W-saturated): the five invariants under the saturated parameterization. -/
theorem thm2A_W_saturated (θ μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD : ℝ) (μ : Cell → ℝ)
    (hμ : μ = saturated μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD) :
    W1 μ = 2 * δ2 ∧ W2 μ = 2 * δ1 ∧ W3 μ = 2 * δ1 + 4 * βDA ∧ W4 μ = 2 * δ2 + 4 * βAD ∧
      W5 θ μ = δ1 + δ2 + βAA * (1 - 2 * θ) + βAD + βDA + βDD :=
  thm2A_W_saturated_proof θ μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD μ hμ

/-- Paper Theorem 2A(1), eq. (W5-tilde): `W̃₅(θ) = β_AA(1 − 2θ) + β_DD` under the saturated
parameterization, and `W̃₅(θ)` vanishes identically on `L_add(θ)`. -/
theorem thm2A_W5tilde (θ μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD : ℝ) :
    W5tilde θ (saturated μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD) = βAA * (1 - 2 * θ) + βDD ∧
      ∀ μ ∈ Ladd θ, W5tilde θ μ = 0 :=
  thm2A_W5tilde_proof θ μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD

/-- Paper Theorem 2A(2), eq. (W5-pure): for pure diploid `G₁G₂` epistasis, `W₁ = ⋯ = W₄ = 0` and
`W₅(θ) = W̃₅(θ) = β_AA(1 − 2θ) = −β_AA D/(p₀₀p₁₁ + p₀₁p₁₀)`; `D = 0 ⟺ θ = ½`, where the model lies in
`L_add(½)`; for `D ≠ 0` (and `β_AA ≠ 0`) it lies outside `L_add(θ)`. -/
theorem thm2A_pure (p : Hap → ℝ) (hp : InteriorSimplex p) (μ0 α1 α2 βAA : ℝ) (μ : Cell → ℝ)
    (hμ : μ = saturated μ0 α1 α2 0 0 βAA 0 0 0) :
    W1 μ = 0 ∧ W2 μ = 0 ∧ W3 μ = 0 ∧ W4 μ = 0 ∧ W5 (theta p) μ = W5tilde (theta p) μ ∧
      W5 (theta p) μ = βAA * (1 - 2 * theta p) ∧
      W5 (theta p) μ = -βAA * LD p / (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) ∧
      (LD p = 0 ↔ theta p = 1 / 2) ∧ (LD p = 0 → μ ∈ Ladd (1 / 2)) ∧
      (LD p ≠ 0 → βAA ≠ 0 → μ ∉ Ladd (theta p)) :=
  thm2A_pure_proof p hp μ0 α1 α2 βAA μ hμ

/-! ## Theorem 2B -/

/-- Paper Theorem 2B(1): under homogeneous Wright inbreeding with `F ∈ [0, 1)`, the cell means of a
chromosome-local additive model are unchanged (corners by linearity, heterozygous cells because
they have zero IBD probability), the double-heterozygote cis fraction is still `θ(p)`, and
`W(θ_true) = 0`. -/
theorem thm2B_inbreeding_invariance (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (F : ℝ) (hF0 : 0 ≤ F)
    (hF1 : F < 1) :
    inbredCellMean F law.ν (addValue μ0 x) = cellMean law.ν (addValue μ0 x) ∧
      (∑ h, ∑ ω, ∑ h', ∑ ω', if IsCis h h' then inbredWeight F (tagLaw p) h ω h' ω' else 0) /
          (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = (1, 1) then inbredWeight F (tagLaw p) h ω h' ω'
            else 0) = theta p ∧
      inbredCellMean F law.ν (addValue μ0 x) ∈ Ladd (theta p) :=
  thm2B_inbreeding_invariance_proof p hp law μ0 x F hF0 hF1

/-- Paper Theorem 2B(1), eq. (em-fixed): for every valid `F ∈ [max_h(−p_h/(1 − p_h)), 1)` the
diplotype probabilities are nonnegative and `p` is a fixed point of the population HWE-EM step. -/
theorem thm2B_em_fixed_point (p : Hap → ℝ) (hp : InteriorSimplex p) (F : ℝ)
    (hF0 : ∀ h, -p h / (1 - p h) ≤ F) (hF1 : F < 1) :
    (∀ h, 0 ≤ (1 - F) * p h ^ 2 + F * p h) ∧ emStep (inbredCellProb F p) (theta p) = p :=
  thm2B_em_fixed_point_proof p hp F hF0 hF1

/-- Paper Theorem 2B(1), scope note: under inbreeding, homozygote corner `h` carries conditional IBD
probability `f_h = F/((1 − F)p_h + F)` and corner variance `σ_ε² + 2(1 + f_h) v_h`, where
`v_h = Var(x | h)`. -/
theorem thm2B_inbred_corner_variance (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (σε2 F : ℝ)
    (hF0 : 0 ≤ F) (hF1 : F < 1) (h : Hap) (v : ℝ)
    (hv : v = (∑ ω, law.ν h ω * x h ω ^ 2) / p h - ((∑ ω, law.ν h ω * x h ω) / p h) ^ 2) :
    inbredCellVar F law.ν (addValue μ0 x) σε2 (geno h h) =
      σε2 + 2 * (1 + F / ((1 - F) * p h + F)) * v :=
  thm2B_inbred_corner_variance_proof p hp law μ0 x σε2 F hF0 hF1 h v hv

/-- Paper Theorem 2B(2), eq. (wahlund): for a mixture of panmictic subpopulations with zero genetic
effect inside each, `|W_i(θ)| ≤ 2‖L_i(θ)‖₁ · max_s|μ₀⁽ˢ⁾ − μ̄₀| · Δ_hap` for all `θ ∈ [0, 1]`, with
`‖L₁‖₁ = ⋯ = ‖L₄‖₁ = 4` and `‖L₅(θ)‖₁ = 2` (any upper bounds `M`, `Δ` of the two maxima). -/
theorem thm2B_wahlund_bound {S : Type*} [Fintype S] (π : S → ℝ) (ps : S → Hap → ℝ) (m0 : S → ℝ)
    (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hps : ∀ s, Simplex (ps s))
    (hP : ∀ g, 0 < ∑ s, π s * cellProb (ps s) g) (M Δ : ℝ)
    (hM : ∀ s, |m0 s - ∑ s', π s' * m0 s'| ≤ M) (hΔ : ∀ g, tvDist (mixPost π ps g) π ≤ Δ)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∀ i : Fin 5, ∑ g, |Lmat θ i g| = if i = 4 then 2 else 4) ∧
      |W1 (mixCellMean π ps m0)| ≤ 2 * 4 * M * Δ ∧ |W2 (mixCellMean π ps m0)| ≤ 2 * 4 * M * Δ ∧
      |W3 (mixCellMean π ps m0)| ≤ 2 * 4 * M * Δ ∧ |W4 (mixCellMean π ps m0)| ≤ 2 * 4 * M * Δ ∧
      |W5 θ (mixCellMean π ps m0)| ≤ 2 * 2 * M * Δ :=
  thm2B_wahlund_bound_proof π ps m0 hπ hπ1 hps hP M Δ hM hΔ θ hθ0 hθ1

/-- Paper Theorem 2B(2), example: the equal mixture of `p⁽¹⁾ = (3/8, 1/8, 1/8, 3/8)` and
`p⁽²⁾ = (¼, ¼, ¼, ¼)` (both with `f₁ = f₂ = ½`, so `F_ST = 0`) with `μ₀⁽¹⁾ = +1`, `μ₀⁽²⁾ = −1` has
pooled `W₁ = −32/455`. -/
theorem thm2B_wahlund_example :
    freq1 (hapVec (3 / 8) (1 / 8) (1 / 8) (3 / 8)) = 1 / 2 ∧
      freq2 (hapVec (3 / 8) (1 / 8) (1 / 8) (3 / 8)) = 1 / 2 ∧
      freq1 (hapVec (1 / 4) (1 / 4) (1 / 4) (1 / 4)) = 1 / 2 ∧
      freq2 (hapVec (1 / 4) (1 / 4) (1 / 4) (1 / 4)) = 1 / 2 ∧
      W1 (mixCellMean (fun _ : Fin 2 => (1 / 2 : ℝ))
        ![hapVec (3 / 8) (1 / 8) (1 / 8) (3 / 8), hapVec (1 / 4) (1 / 4) (1 / 4) (1 / 4)]
        ![1, -1]) = -32 / 455 :=
  thm2B_wahlund_example_proof

/-! ## Theorem 3 -/

/-- Paper Theorem 3(1), eq. (dvar): for a chromosome-local additive (or cis-only) model with
diplotype-and-allele residual exogeneity and homoscedasticity, all haplotype variances and `σ_ε²`
cancel: `Δ_Var(1,1) = θ(1 − θ) I_AA²/4 ≥ 0`; the four edge variances are corner averages. -/
theorem thm3_variance_identity (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω]
    (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (σε2 : ℝ) (μ σ2 : Cell → ℝ)
    (hμ : μ = cellMean law.ν (addValue μ0 x)) (hσ : σ2 = cellVar law.ν (addValue μ0 x) σε2) :
    dVar (theta p) σ2 = theta p * (1 - theta p) * IAA μ ^ 2 / 4 ∧ 0 ≤ dVar (theta p) σ2 ∧
      σ2 (0, 1) = (σ2 (0, 0) + σ2 (0, 2)) / 2 ∧ σ2 (1, 0) = (σ2 (0, 0) + σ2 (2, 0)) / 2 ∧
      σ2 (1, 2) = (σ2 (0, 2) + σ2 (2, 2)) / 2 ∧ σ2 (2, 1) = (σ2 (2, 0) + σ2 (2, 2)) / 2 :=
  thm3_variance_identity_proof p hp law μ0 x σε2 μ σ2 hμ hσ

/-- Paper Theorem 3(1) and 3(3): under pure diploid epistasis `Y = f(G₁, G₂) + ε`, `Δ_Var(1,1) ≡ 0`
and the phased contrast `Δ_ph = 0`. -/
theorem thm3_pure_diploid (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω]
    (law : ChromLaw Ω p) (f : Cell → ℝ) (σε2 θ : ℝ) :
    dVar θ (cellVar law.ν (fun h _ h' _ => f (geno h h')) σε2) = 0 ∧
      phaseContrast law.ν (fun h _ h' _ => f (geno h h')) = 0 :=
  thm3_pure_diploid_proof p hp law f σε2 θ

/-- Paper Theorem 3(2): `(1 − 2θ)² + 4θ(1 − θ) = 1`; `θ(1 − θ) I_AA²/4 ≤ I_AA²/16`, and when
`I_AA ≠ 0` the maximum `I_AA²/16` is attained exactly at `θ = ½` (`D = 0`). -/
theorem thm3_complementarity (θ I : ℝ) :
    (1 - 2 * θ) ^ 2 + 4 * θ * (1 - θ) = 1 ∧ θ * (1 - θ) * I ^ 2 / 4 ≤ I ^ 2 / 16 ∧
      (I ≠ 0 → (θ * (1 - θ) * I ^ 2 / 4 = I ^ 2 / 16 ↔ θ = 1 / 2)) :=
  thm3_complementarity_proof θ I

/-- Paper Theorem 3(3): for every chromosome-local additive (and cis-only) model the phased
double-heterozygote contrast is `Δ_ph = I_AA/2`. -/
theorem thm3_phase_contrast (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω]
    (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) :
    phaseContrast law.ν (addValue μ0 x) = IAA (cellMean law.ν (addValue μ0 x)) / 2 :=
  thm3_phase_contrast_proof p hp law μ0 x

/-- Paper Theorem 3(3), eq. (switch): under genotype-only phasing with symmetric switch error
`p_sw ∈ [0, ½)` and called cis fraction `θ' = θ(1 − p_sw) + (1 − θ)p_sw`, the called-phase contrast is
`θ(1 − θ)(1 − 2p_sw)/(θ'(1 − θ')) · I_AA/2`. -/
theorem thm3_switch_error (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω]
    (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (psw : ℝ) (hpsw0 : 0 ≤ psw)
    (hpsw1 : psw < 1 / 2) (θ' : ℝ) (hθ' : θ' = theta p * (1 - psw) + (1 - theta p) * psw) :
    calledMean law.ν (addValue μ0 x) psw true - calledMean law.ν (addValue μ0 x) psw false =
      theta p * (1 - theta p) * (1 - 2 * psw) / (θ' * (1 - θ')) *
        (IAA (cellMean law.ν (addValue μ0 x)) / 2) :=
  thm3_switch_error_proof p hp law μ0 x psw hpsw0 hpsw1 θ' hθ'

/-- Paper Theorem 3(3): the attenuation prefactor obeys
`θ(1 − θ)(1 − 2p_sw)/(θ'(1 − θ')) ≤ 1 − 2p_sw`, with equality iff `θ = ½` or `p_sw = 0`;
`θ'(1 − θ') = θ(1 − θ) + p_sw(1 − p_sw)(1 − 2θ)²`. -/
theorem thm3_switch_prefactor (θ psw θ' : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hpsw0 : 0 ≤ psw)
    (hpsw1 : psw < 1 / 2) (hθ' : θ' = θ * (1 - psw) + (1 - θ) * psw) :
    θ' * (1 - θ') = θ * (1 - θ) + psw * (1 - psw) * (1 - 2 * θ) ^ 2 ∧
      θ * (1 - θ) * (1 - 2 * psw) / (θ' * (1 - θ')) ≤ 1 - 2 * psw ∧
      (θ * (1 - θ) * (1 - 2 * psw) / (θ' * (1 - θ')) = 1 - 2 * psw ↔ θ = 1 / 2 ∨ psw = 0) :=
  thm3_switch_prefactor_proof θ psw θ' hθ0 hθ1 hpsw0 hpsw1 hθ'

/-! ## Theorem 4 -/

/-- Paper Theorem 4(1), eq. (W-dom): the invariants of the dominance architecture are the
squared-distance sums of the conditional allele frequencies `q_{k,h}`. -/
theorem thm4_W_dom (p : Hap → ℝ) (hp : InteriorSimplex p) {K : ℕ}
    (law : ChromLaw (Fin K → Fin 2) p) (μ0 : ℝ) (a d : Fin K → ℝ) :
    Wvec (theta p) (cellMean law.ν (domValue μ0 a d)) =
      domW (theta p) (fun k h => condFreq law.ν p k h) d :=
  thm4_W_dom_proof p hp law μ0 a d

/-- Paper Theorem 4(2): on `+K_quad(θ)` the five invariants are `≥ 0`, on `−K_quad(θ)` they are `≤ 0`. -/
theorem thm4_uniform_sign (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : Fin 5 → ℝ) :
    (w ∈ KquadPlus θ → ∀ i, 0 ≤ w i) ∧ (-w ∈ KquadPlus θ → ∀ i, w i ≤ 0) :=
  thm4_uniform_sign_proof θ hθ0 hθ1 w

/-- Paper Theorem 4(2), eq. (gram) and Euler's quadrilateral inequality: every `w ∈ K_quad(θ)`
has `ℓ₁², ℓ₂² ≥ 0` with `|2w₅| = θℓ₁² + (1 − θ)ℓ₂²`, Gram matrix `G ⪰ 0` (`e_i² = |w_i|`), and
`ℓ₁² + ℓ₂² ≤ e₁² + e₂² + e₃² + e₄²`. -/
theorem thm4_gram (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : Fin 5 → ℝ) (hw : w ∈ Kquad θ) :
    ∃ l1sq l2sq : ℝ, 0 ≤ l1sq ∧ 0 ≤ l2sq ∧ |2 * w 4| = θ * l1sq + (1 - θ) * l2sq ∧
      (gramMat |w 0| |w 1| |w 2| |w 3| l1sq l2sq).PosSemidef ∧
      l1sq + l2sq ≤ |w 0| + |w 1| + |w 2| + |w 3| :=
  thm4_gram_proof θ hθ0 hθ1 w hw

/-- Paper Theorem 4(2): a single untagged variant (`K = 1`) has a Gram matrix of rank at most `1`. -/
theorem thm4_gram_single (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (q : Fin 1 → Hap → ℝ)
    (d : Fin 1 → ℝ) (hq : ∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) :
    ∃ l1sq l2sq : ℝ, 0 ≤ l1sq ∧ 0 ≤ l2sq ∧ |2 * domW θ q d 4| = θ * l1sq + (1 - θ) * l2sq ∧
      (gramMat |domW θ q d 0| |domW θ q d 1| |domW θ q d 2| |domW θ q d 3| l1sq l2sq).PosSemidef ∧
      (gramMat |domW θ q d 0| |domW θ q d 1| |domW θ q d 2| |domW θ q d 3| l1sq l2sq).rank ≤ 1 :=
  thm4_gram_single_proof θ hθ0 hθ1 q d hq

/-- Paper Theorem 4(2), converse: every uniform-sign vector satisfying eq. (gram) is the invariant
vector of at most three binary same-sign dominant untagged variants. -/
theorem thm4_gram_converse (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : Fin 5 → ℝ)
    (hsign : (∀ i, 0 ≤ w i) ∨ (∀ i, w i ≤ 0)) (l1sq l2sq : ℝ) (hl1 : 0 ≤ l1sq) (hl2 : 0 ≤ l2sq)
    (h5 : |2 * w 4| = θ * l1sq + (1 - θ) * l2sq)
    (hG : (gramMat |w 0| |w 1| |w 2| |w 3| l1sq l2sq).PosSemidef) :
    ∃ (q : Fin 3 → Hap → ℝ) (d : Fin 3 → ℝ), (∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) ∧
      ((∀ k, 0 ≤ d k) ∨ (∀ k, d k ≤ 0)) ∧ w = domW θ q d :=
  thm4_gram_converse_proof θ hθ0 hθ1 w hsign l1sq l2sq hl1 hl2 h5 hG

/-- Paper Theorem 4(2): every nine-cell mean vector `μ` with `W(μ) ∈ K_quad(θ)` is realized by at
most four untagged variants (three same-sign dominant variants plus one additive variant). -/
theorem thm4_realize_mean (p : Hap → ℝ) (hp : InteriorSimplex p) (μ : Cell → ℝ)
    (hμ : Wvec (theta p) μ ∈ Kquad (theta p)) :
    ∃ (q : Fin 4 → Hap → ℝ) (μ0 : ℝ) (a d : Fin 4 → ℝ), (∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) ∧
      ((∀ k, 0 ≤ d k) ∨ (∀ k, d k ≤ 0)) ∧ d 3 = 0 ∧
      cellMean (bernoulliLaw p q) (domValue μ0 a d) = μ :=
  thm4_realize_mean_proof p hp μ hμ

/-- Paper Theorem 4(2): condition (gram) implies the triangle bounds behind eq. (triangle)
(`ℓ₁ ≤ min(e₁ + e₃, e₂ + e₄)`, `ℓ₂ ≤ min(e₁ + e₂, e₃ + e₄)`) and Euler's inequality
`ℓ₁² + ℓ₂² ≤ ∑ e_i²`. -/
theorem thm4_gram_implies (e1sq e2sq e3sq e4sq l1sq l2sq : ℝ) (he1 : 0 ≤ e1sq) (he2 : 0 ≤ e2sq)
    (he3 : 0 ≤ e3sq) (he4 : 0 ≤ e4sq) (hl1 : 0 ≤ l1sq) (hl2 : 0 ≤ l2sq)
    (hG : (gramMat e1sq e2sq e3sq e4sq l1sq l2sq).PosSemidef) :
    l1sq ≤ (min (Real.sqrt e1sq + Real.sqrt e3sq) (Real.sqrt e2sq + Real.sqrt e4sq)) ^ 2 ∧
      l2sq ≤ (min (Real.sqrt e1sq + Real.sqrt e2sq) (Real.sqrt e3sq + Real.sqrt e4sq)) ^ 2 ∧
      l1sq + l2sq ≤ e1sq + e2sq + e3sq + e4sq :=
  thm4_gram_implies_proof e1sq e2sq e3sq e4sq l1sq l2sq he1 he2 he3 he4 hl1 hl2 hG

/-- Paper Theorem 4(2), eq. (triangle): the min-path quadrilateral bound on `K_quad(θ)`. -/
theorem thm4_quadrilateral (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : Fin 5 → ℝ)
    (hw : w ∈ Kquad θ) :
    |2 * w 4| ≤ θ * (min (Real.sqrt |w 0| + Real.sqrt |w 2|) (Real.sqrt |w 1| + Real.sqrt |w 3|)) ^ 2 +
      (1 - θ) * (min (Real.sqrt |w 0| + Real.sqrt |w 1|) (Real.sqrt |w 2| + Real.sqrt |w 3|)) ^ 2 :=
  thm4_quadrilateral_proof θ hθ0 hθ1 w hw

/-- Paper Theorem 4(2), eq. (euler-half): at `θ = ½`,
`2W̃₅(½) = −4 ∑ₖ dₖ ((q_{k,00} + q_{k,11})/2 − (q_{k,01} + q_{k,10})/2)²`, which is `≤ 0` when every
`dₖ ≥ 0` and `≥ 0` when every `dₖ ≤ 0`. -/
theorem thm4_euler_half (p : Hap → ℝ) (hp : InteriorSimplex p) (hθ : theta p = 1 / 2) {K : ℕ}
    (law : ChromLaw (Fin K → Fin 2) p) (μ0 : ℝ) (a d : Fin K → ℝ) :
    2 * W5tilde (1 / 2) (cellMean law.ν (domValue μ0 a d)) =
        -4 * ∑ k, d k * ((condFreq law.ν p k (0, 0) + condFreq law.ν p k (1, 1)) / 2 -
          (condFreq law.ν p k (0, 1) + condFreq law.ν p k (1, 0)) / 2) ^ 2 ∧
      ((∀ k, 0 ≤ d k) → 2 * W5tilde (1 / 2) (cellMean law.ν (domValue μ0 a d)) ≤ 0) ∧
      ((∀ k, d k ≤ 0) → 0 ≤ 2 * W5tilde (1 / 2) (cellMean law.ν (domValue μ0 a d))) :=
  thm4_euler_half_proof p hp hθ law μ0 a d

/-- Paper Theorem 4(2), last sentences: whenever `D ≠ 0` and `β_AA ≠ 0`, pure diploid `G₁G₂`
epistasis has `W₁ = ⋯ = W₄ = 0`, `|2W₅(θ)| = 2|β_AA||1 − 2θ| > 0`, and lies outside `K_quad(θ)`. -/
theorem thm4_pure_outside (p : Hap → ℝ) (hp : InteriorSimplex p) (μ0 α1 α2 βAA : ℝ)
    (hD : LD p ≠ 0) (hβ : βAA ≠ 0) :
    |2 * W5 (theta p) (saturated μ0 α1 α2 0 0 βAA 0 0 0)| = 2 * |βAA| * |1 - 2 * theta p| ∧
      0 < 2 * |βAA| * |1 - 2 * theta p| ∧
      Wvec (theta p) (saturated μ0 α1 α2 0 0 βAA 0 0 0) ∉ Kquad (theta p) :=
  thm4_pure_outside_proof p hp μ0 α1 α2 βAA hD hβ

/-- Paper Theorem 4(3), `K = 2` unadjusted rhombus: `d = (d, −d)` with the rhombus frequencies has
`W₁ = ⋯ = W₄ = 0` and `W₅(θ) = d(2θ − 1)`, the invariants of diploid `G₁G₂` with `β_AA = −d`; yet
(for `a = 0`, independent Bernoulli alleles) `Δ_ph = d ≠ 0` and `Δ_Var(1,1) = d²θ(1 − θ) > 0`. -/
theorem thm4_rhombus (p : Hap → ℝ) (hp : InteriorSimplex p) (dd σε2 : ℝ) (hd : 0 < dd) :
    domW (theta p) rhombusQ ![dd, -dd] = ![0, 0, 0, 0, dd * (2 * theta p - 1)] ∧
      Wvec (theta p) (saturated 0 0 0 0 0 (-dd) 0 0 0) = ![0, 0, 0, 0, dd * (2 * theta p - 1)] ∧
      phaseContrast (bernoulliLaw p rhombusQ) (domValue 0 0 ![dd, -dd]) = dd ∧
      dVar (theta p) (cellVar (bernoulliLaw p rhombusQ) (domValue 0 0 ![dd, -dd]) σε2) =
        dd ^ 2 * theta p * (1 - theta p) ∧
      0 < dd ^ 2 * theta p * (1 - theta p) :=
  thm4_rhombus_proof p hp dd σε2 hd

/-- Paper Theorem 4(3), `K = 3` phase- and `Δ_Var`-blind construction: `μ₀ = ½`, `a = (−1, 0, −1)`,
`d = (1, −1, 0)` with frequencies `k3Q` match all ten diplotype means of `−G₁G₂`, both phased means
(`−1`), corner and within-phase genetic variances (`¼` on `{00,11}`, `¾` on `{01,10}`), so
`Δ_ph = 0` and `Δ_Var(1,1) = 0` although `W₅(θ) = 2θ − 1`; the edge cells `(1,2)` and `(2,1)`
carry genetic variance `5/4`. -/
theorem thm4_K3 (p : Hap → ℝ) (hp : InteriorSimplex p) (σε2 : ℝ) :
    (∀ h h', condExp (bernoulliLaw p k3Q) (fun a b => a = h ∧ b = h')
        (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) =
          -(((geno h h').1.val : ℝ) * (geno h h').2.val)) ∧
      cellMean (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) =
        saturated 0 0 0 0 0 (-1) 0 0 0 ∧
      condExp (bernoulliLaw p k3Q) IsCis (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) = -1 ∧
      condExp (bernoulliLaw p k3Q) IsTrans (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) = -1 ∧
      condVar (bernoulliLaw p k3Q) IsCis (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 =
        σε2 + 1 / 4 ∧
      condVar (bernoulliLaw p k3Q) IsTrans (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 =
        σε2 + 3 / 4 ∧
      cellVar (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 (0, 0) =
        σε2 + 1 / 4 ∧
      cellVar (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 (2, 2) =
        σε2 + 1 / 4 ∧
      cellVar (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 (0, 2) =
        σε2 + 3 / 4 ∧
      cellVar (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 (2, 0) =
        σε2 + 3 / 4 ∧
      phaseContrast (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) = 0 ∧
      dVar (theta p) (cellVar (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2) =
        0 ∧
      W5 (theta p) (cellMean (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0])) =
        2 * theta p - 1 ∧
      cellVar (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 (1, 2) =
        σε2 + 5 / 4 ∧
      cellVar (bernoulliLaw p k3Q) (domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) σε2 (2, 1) =
        σε2 + 5 / 4 :=
  thm4_K3_proof p hp σε2

/-- Paper Theorem 4(3), eq. (k4-id): with haplotype copy counts `n_h`, every diplotype satisfies
`2n₁₁ + ½[−1{n₀₀ = 1} + 1{n₀₁ = 1} + 1{n₁₀ = 1} − 1{n₁₁ = 1}] = G₁G₂`. -/
theorem thm4_K4_identity (h h' : Hap) :
    2 * (copyCount h h' (1, 1) : ℝ) +
        1 / 2 * (-(if copyCount h h' (0, 0) = 1 then 1 else 0) +
          (if copyCount h h' (0, 1) = 1 then 1 else 0) +
          (if copyCount h h' (1, 0) = 1 then 1 else 0) -
          (if copyCount h h' (1, 1) = 1 then 1 else 0)) =
      ((geno h h').1.val : ℝ) * (geno h h').2.val :=
  thm4_K4_identity_proof h h'

/-! ## Theorem 5B -/

/-- Paper Theorem 5B(1), eq. (SW5): every corner singularity cancels,
`S_{W₅}(p) = 4D²/((p₀₀ + p₁₁)² + (p₀₁ + p₁₀)²)`. -/
theorem thm5B_SW5 (p : Hap → ℝ) (hp : InteriorSimplex p) :
    SW5 p = 4 * LD p ^ 2 / ((p (0, 0) + p (1, 1)) ^ 2 + (p (0, 1) + p (1, 0)) ^ 2) :=
  thm5B_SW5_proof p hp

/-- Paper Theorem 5B(1), eq. (SW5): on the closed simplex the closed form is `≤ ¼`, with equality
exactly at the complete-LD points `(½, 0, 0, ½)` and `(0, ½, ½, 0)`. -/
theorem thm5B_SW5_bound (p : Hap → ℝ) (hp : Simplex p) :
    4 * LD p ^ 2 / ((p (0, 0) + p (1, 1)) ^ 2 + (p (0, 1) + p (1, 0)) ^ 2) ≤ 1 / 4 ∧
      (4 * LD p ^ 2 / ((p (0, 0) + p (1, 1)) ^ 2 + (p (0, 1) + p (1, 0)) ^ 2) = 1 / 4 ↔
        p = hapVec (1 / 2) 0 0 (1 / 2) ∨ p = hapVec 0 (1 / 2) (1 / 2) 0) :=
  thm5B_SW5_bound_proof p hp

/-- Paper Theorem 5B(1): along the equal-MAF symmetric slice (`f₁ = f₂ = ½`, `r² = r²`),
`S_{W₅} = r²/(2(1 + r²))`, which increases strictly in `r²` to `¼` at `r² = 1`. -/
theorem thm5B_SW5_slice (r : ℝ) (hr0 : -1 < r) (hr1 : r < 1) :
    InteriorSimplex (symP r) ∧ freq1 (symP r) = 1 / 2 ∧ freq2 (symP r) = 1 / 2 ∧
      LD (symP r) ^ 2 /
          (freq1 (symP r) * (1 - freq1 (symP r)) * freq2 (symP r) * (1 - freq2 (symP r))) = r ^ 2 ∧
      SW5 (symP r) = r ^ 2 / (2 * (1 + r ^ 2)) ∧
      StrictMonoOn (fun t : ℝ => t / (2 * (1 + t))) (Set.Icc 0 1) ∧
      (fun t : ℝ => t / (2 * (1 + t))) 1 = 1 / 4 :=
  thm5B_SW5_slice_proof r hr0 hr1

/-- Paper Theorem 5B(2), eq. (Squad-sym): on the equal-MAF four-haplotype slice,
`S_quad(r) = r²(1 − r)²/(4(5r² + 2r + 1))` for `r ∈ (0, 1)`, and `S_quad = 0` at `r = 0`. -/
theorem thm5B_Squad_slice (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Squad (symP r) = r ^ 2 * (1 - r) ^ 2 / (4 * (5 * r ^ 2 + 2 * r + 1)) ∧ Squad (symP 0) = 0 :=
  thm5B_Squad_slice_proof r hr0 hr1

/-- Paper Theorem 5B(2): the closed form vanishes at `r = 0` and `r = 1` and is uniquely maximized on
`(0, 1)` at the positive root `r*` of `5r³ + 3r² + r − 1 = 0`; `r* ≈ 0.3634909`, `r*² ≈ 0.1321256`,
`S*_quad ≈ 0.0056050`, and `S*_{W₅}/S*_quad` exceeds the global penalty ratio by `≈ 2.788`. -/
theorem thm5B_Squad_slice_peak :
    (fun r : ℝ => r ^ 2 * (1 - r) ^ 2 / (4 * (5 * r ^ 2 + 2 * r + 1))) 0 = 0 ∧
      (fun r : ℝ => r ^ 2 * (1 - r) ^ 2 / (4 * (5 * r ^ 2 + 2 * r + 1))) 1 = 0 ∧
      ∃! rs : ℝ, 0 < rs ∧ rs < 1 ∧ 5 * rs ^ 3 + 3 * rs ^ 2 + rs - 1 = 0 ∧
        (∀ r, 0 < r → r < 1 → r ≠ rs →
          r ^ 2 * (1 - r) ^ 2 / (4 * (5 * r ^ 2 + 2 * r + 1)) <
            rs ^ 2 * (1 - rs) ^ 2 / (4 * (5 * rs ^ 2 + 2 * rs + 1))) ∧
        0.36349085 < rs ∧ rs < 0.36349095 ∧ 0.13212555 < rs ^ 2 ∧ rs ^ 2 < 0.13212565 ∧
        0.00560495 < rs ^ 2 * (1 - rs) ^ 2 / (4 * (5 * rs ^ 2 + 2 * rs + 1)) ∧
        rs ^ 2 * (1 - rs) ^ 2 / (4 * (5 * rs ^ 2 + 2 * rs + 1)) < 0.00560505 ∧
        2.7875 < (1 / 64) / (rs ^ 2 * (1 - rs) ^ 2 / (4 * (5 * rs ^ 2 + 2 * rs + 1))) ∧
        (1 / 64) / (rs ^ 2 * (1 - rs) ^ 2 / (4 * (5 * rs ^ 2 + 2 * rs + 1))) < 2.7885 :=
  thm5B_Squad_slice_peak_proof

/-- Paper Theorem 5B(3), eq. (Squad-global): for every interior `p`,
`S_quad(p) ≤ (1/64)(|1 − 2θ|/max(θ, 1 − θ))² ≤ 1/64`. -/
theorem thm5B_Squad_global (p : Hap → ℝ) (hp : InteriorSimplex p) :
    Squad p ≤ 1 / 64 * (|1 - 2 * theta p| / max (theta p) (1 - theta p)) ^ 2 ∧
      1 / 64 * (|1 - 2 * theta p| / max (theta p) (1 - theta p)) ^ 2 ≤ 1 / 64 :=
  thm5B_Squad_global_proof p hp

/-- Paper Theorem 5B(3): the supremum `1/64` is approached continuously from the interior along
`p_ε = (½ − ε, ¼, ¼, ε)`, so `sup_{int Δ₃} S_quad = 1/64`; `S*_{W₅}/S*_quad = 16`. -/
theorem thm5B_Squad_sup :
    IsLUB (Squad '' {p | InteriorSimplex p}) (1 / 64) ∧
    Filter.Tendsto (fun ε : ℝ => Squad (hapVec (1 / 2 - ε) (1 / 4) (1 / 4) ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 64)) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 8 → InteriorSimplex (hapVec (1 / 2 - ε) (1 / 4) (1 / 4) ε)) ∧
      (1 / 4 : ℝ) / (1 / 64) = 16 :=
  thm5B_Squad_sup_proof

/-- Paper Theorem 5B(3): the supremum `1/64` is attained only as a boundary supremum, uniquely up to
allele relabeling at `(½, ¼, ¼, 0)`: every convergent sequence of interior haplotype distributions
along which `S_quad → 1/64` converges to one of the four relabelings of `(½, ¼, ¼, 0)`. -/
theorem thm5B_Squad_unique (ps : ℕ → Hap → ℝ) (p : Hap → ℝ)
    (hint : ∀ n, InteriorSimplex (ps n))
    (hp : Filter.Tendsto ps Filter.atTop (nhds p))
    (hlim : Filter.Tendsto (fun n => Squad (ps n)) Filter.atTop (nhds (1 / 64))) :
    p = hapVec (1 / 2) (1 / 4) (1 / 4) 0 ∨ p = hapVec 0 (1 / 4) (1 / 4) (1 / 2) ∨
      p = hapVec (1 / 4) (1 / 2) 0 (1 / 4) ∨ p = hapVec (1 / 4) 0 (1 / 2) (1 / 4) :=
  thm5B_Squad_unique_proof ps p hint hp hlim

/-- Paper Theorem 5B(4): at `f₁ = f₂ = ½`, `D = 0`, `P₁₁ = ¼` and the corners have probability
`1/16`; the variance factors are `16` (heteroscedasticity-immune `Δ_Var(1,1)`) and `32/3` (pooled
baseline), and `Δ_Var = I_AA²/16` gives the non-centralities `N(I_AA/σ)⁴/4096` and
`3N(I_AA/σ)⁴/8192`. -/
theorem thm5B_variance_channel :
    cellProb (symP 0) (1, 1) = 1 / 4 ∧ cellProb (symP 0) (0, 0) = 1 / 16 ∧
      cellProb (symP 0) (0, 2) = 1 / 16 ∧ cellProb (symP 0) (2, 0) = 1 / 16 ∧
      cellProb (symP 0) (2, 2) = 1 / 16 ∧
      2 / cellProb (symP 0) (1, 1) + 4 * (1 / 2 / 2) ^ 2 * (2 / cellProb (symP 0) (0, 0)) = 16 ∧
      2 / (1 / 4 : ℝ) + 2 / (3 / 4) = 32 / 3 ∧
      ∀ N I σ : ℝ, σ ≠ 0 →
        N * ((1 / 2 * (1 - 1 / 2) * I ^ 2 / 4) / σ ^ 2) ^ 2 / 16 = N * (I / σ) ^ 4 / 4096 ∧
        N * ((1 / 2 * (1 - 1 / 2) * I ^ 2 / 4) / σ ^ 2) ^ 2 / (32 / 3) =
          3 * N * (I / σ) ^ 4 / 8192 :=
  thm5B_variance_channel_proof

/-! ## Theorem 6 -/

/-- Paper Theorem 6: across ancestries with a conserved pure diploid `β_AA G₁G₂`, every ancestry with
`D_a ≠ 0` identifies `β_AA = W₅⁽ᵃ⁾(θ_a)/(1 − 2θ_a)`; the summed `W₅` non-centrality is positive as soon
as one ancestry has `D_a ≠ 0`; ancestry-specific untagged additive architectures give `W₅⁽ᵃ⁾ = 0`. -/
theorem thm6_multi_ancestry {A : Type*} [Fintype A] (ps : A → Hap → ℝ)
    (hps : ∀ a, InteriorSimplex (ps a)) (w : A → ℝ) (hw : ∀ a, 0 < w a) (μ0 α1 α2 : A → ℝ)
    (βAA : ℝ) :
    (∀ a, LD (ps a) ≠ 0 →
        W5 (theta (ps a)) (saturated (μ0 a) (α1 a) (α2 a) 0 0 βAA 0 0 0) /
          (1 - 2 * theta (ps a)) = βAA) ∧
      ((∃ a, LD (ps a) ≠ 0) → 0 < ∑ a, w a * SW5 (ps a)) ∧
      ∀ a (K : ℕ) (law : ChromLaw (Fin K → Fin 2) (ps a)) (m : ℝ) (β : Fin K → ℝ),
        W5 (theta (ps a)) (cellMean law.ν (addValue m (untaggedAdd β))) = 0 :=
  thm6_multi_ancestry_proof ps hps w hw μ0 α1 α2 βAA

/-- Paper Theorem 6(1), parenthetical: under ancestry-specific dominance cones the `S_quad`
non-centrality is nonnegative, positive whenever `D ≠ 0`, and the summed multi-ancestry
`∑ₐ w_a S_quad(p⁽ᵃ⁾)` is positive as soon as one ancestry has `D_a ≠ 0`. -/
theorem thm6_Squad_pos {A : Type*} [Fintype A] (ps : A → Hap → ℝ)
    (hps : ∀ a, InteriorSimplex (ps a)) (w : A → ℝ) (hw : ∀ a, 0 < w a) :
    (∀ a, 0 ≤ Squad (ps a)) ∧ (∀ a, LD (ps a) ≠ 0 → 0 < Squad (ps a)) ∧
      ((∃ a, LD (ps a) ≠ 0) → 0 < ∑ a, w a * Squad (ps a)) :=
  thm6_Squad_pos_proof ps hps w hw

end PhantomEpistasis
