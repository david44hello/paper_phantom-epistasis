-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PhantomEpistasis.Proofs.AdditivePower
public import PhantomEpistasis.Proofs.Ancestry
public import PhantomEpistasis.Proofs.Attained
public import PhantomEpistasis.Proofs.Bernoulli
public import PhantomEpistasis.Proofs.Boundary
public import PhantomEpistasis.Proofs.CellMeans
public import PhantomEpistasis.Proofs.Channel
public import PhantomEpistasis.Proofs.Checkerboard
public import PhantomEpistasis.Proofs.CountLimits
public import PhantomEpistasis.Proofs.CountMoments
public import PhantomEpistasis.Proofs.Details
public import PhantomEpistasis.Proofs.Dominance
public import PhantomEpistasis.Proofs.Estimator
public import PhantomEpistasis.Proofs.Expansion
public import PhantomEpistasis.Proofs.Fisher
public import PhantomEpistasis.Proofs.FisherMatrix
public import PhantomEpistasis.Proofs.Gram
public import PhantomEpistasis.Proofs.Inbred
public import PhantomEpistasis.Proofs.Likelihood
public import PhantomEpistasis.Proofs.Mixed
public import PhantomEpistasis.Proofs.Moments
public import PhantomEpistasis.Proofs.Phase
public import PhantomEpistasis.Proofs.Projection
public import PhantomEpistasis.Proofs.Realize
public import PhantomEpistasis.Proofs.SampleVariance
public import PhantomEpistasis.Proofs.Sampling
public import PhantomEpistasis.Proofs.SecondMoment
public import PhantomEpistasis.Proofs.Separation
public import PhantomEpistasis.Proofs.Symmetric
public import PhantomEpistasis.Proofs.Thm1
public import PhantomEpistasis.Proofs.Thm2
public import PhantomEpistasis.Proofs.Thm3Algebra
public import PhantomEpistasis.Proofs.Trait
public import PhantomEpistasis.Proofs.TraitMixtures
public import PhantomEpistasis.Proofs.Unique
public import PhantomEpistasis.Proofs.Variance

/-!
# The statements of Section 2, in the order of the paper

Some conditions of the paper on the ranges of parameters are not needed by the proofs. They stand in the statements all the same.
-/

set_option linter.unusedVariables false

public section

namespace PhantomEpistasis

open Finset Matrix MeasureTheory ProbabilityTheory Filter Topology Asymptotics

/-! ## Section 2.1 -/

/-- Section 2.1, eqs. (theta) and (one-minus-2theta): `θ` is the cis-phase probability of double heterozygotes under two-locus HWE, `θ ∈ (0, 1)`, and `1 − 2θ = −D /
(p₀₀p₁₁ + p₀₁p₁₀)`. -/
theorem setup_theta (p : Hap → ℝ) (hp : InteriorSimplex p) :
    probEv (tagLaw p) IsCis / probEv (tagLaw p) (fun h h' => geno h h' = (1, 1)) = theta p ∧ 0 < theta p ∧ theta p < 1 ∧
      1 - 2 * theta p = -LD p / (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) :=
  setup_theta_proof p hp

/-! ## The finite sums are the moments of a random trait -/

section Trait

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- The setting can be realized: for every chromosome law some probability space carries two independent chromosomes with this law. -/
theorem trait_model_exists (p : Hap → ℝ) (hp : InteriorSimplex p) (law : ChromLaw Ω p) :
    ∃ P : Measure ((Hap × Ω) × (Hap × Ω)), IsProbabilityMeasure P ∧ TwoChromosomes P law.ν Prod.fst Prod.snd :=
  trait_model_exists_proof p hp law

/-- Section 2.1 and Theorem 1: for a trait `Y` on any probability space, with two independent chromosomes of law `ν` and a residual with `E[ε | G₁, G₂] = 0`, every
genotype cell has the positive probability `P_g`, and `E[Y | G = g]` is the finite sum `cellMean`. -/
theorem trait_cell_mean (p : Hap → ℝ) (hp : InteriorSimplex p) (law : ChromLaw Ω p) (P : Measure Ω₀) [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω)
    (hX : TwoChromosomes P law.ν X X') (y : Hap → Ω → Hap → Ω → ℝ) (Y : Ω₀ → ℝ) (hY : Integrable Y P) (hres : P[residual y X X' Y | genoInfo X X'] =ᵐ[P] 0) (g : Cell) :
    P.real {o | genoOf X X' o = g} = cellProb p g ∧ 0 < cellProb p g ∧ ∫ o, Y o ∂P[|{o | genoOf X X' o = g}] = cellMean law.ν y g :=
  trait_cell_mean_proof p hp law P X X' hX y Y hY hres g

/-- Theorems 1(3), 3(3) and 4: if the residual has mean `0` given both chromosomes' haplotypes and untagged alleles, then for every event `E` of the two haplotypes with
positive probability, for example one diplotype or one phase, the conditional mean of the trait is the finite sum `condExp`. -/
theorem trait_event_mean (p : Hap → ℝ) (law : ChromLaw Ω p) (P : Measure Ω₀) [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω)
    (hX : TwoChromosomes P law.ν X X') (y : Hap → Ω → Hap → Ω → ℝ) (Y : Ω₀ → ℝ) (hY : Integrable Y P)
    (hres : P[residual y X X' Y | stateInfo X X'] =ᵐ[P] 0) (E : Hap → Hap → Prop) [DecidableRel E] (hE : 0 < probEv law.ν E) :
    P.real {o | E (X o).1 (X' o).1} = probEv law.ν E ∧ ∫ o, Y o ∂P[|{o | E (X o).1 (X' o).1}] = condExp law.ν E y :=
  trait_event_mean_proof p law P X X' hX y Y hY hres E hE

/-- Theorems 3 and 4: if the residual has mean `0` and variance `σ_ε²` given both chromosomes' haplotypes and untagged alleles (eq. exog), then for every event `E` of the
two haplotypes with positive probability, the conditional mean and variance of the trait are the finite sums `condExp` and `condVar`. -/
theorem trait_moments (p : Hap → ℝ) (law : ChromLaw Ω p) (P : Measure Ω₀) [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω)
    (hX : TwoChromosomes P law.ν X X') (y : Hap → Ω → Hap → Ω → ℝ) (Y : Ω₀ → ℝ) (hY : MemLp Y 2 P) (σε2 : ℝ)
    (hres : P[residual y X X' Y | stateInfo X X'] =ᵐ[P] 0) (hvar : Var[residual y X X' Y; P | stateInfo X X'] =ᵐ[P] fun _ => σε2)
    (E : Hap → Hap → Prop) [DecidableRel E] (hE : 0 < probEv law.ν E) :
    P.real {o | E (X o).1 (X' o).1} = probEv law.ν E ∧ ∫ o, Y o ∂P[|{o | E (X o).1 (X' o).1}] = condExp law.ν E y ∧
      Var[Y; P[|{o | E (X o).1 (X' o).1}]] = condVar law.ν E y σε2 :=
  trait_moments_proof p law P X X' hX y Y hY σε2 hres hvar E hE

/-- Theorem 3(1): under eq. (exog), `Var(Y | G = g)` is the finite sum `cellVar`. -/
theorem trait_cell_variance (p : Hap → ℝ) (hp : InteriorSimplex p) (law : ChromLaw Ω p) (P : Measure Ω₀) [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω)
    (hX : TwoChromosomes P law.ν X X') (y : Hap → Ω → Hap → Ω → ℝ) (Y : Ω₀ → ℝ) (hY : MemLp Y 2 P) (σε2 : ℝ)
    (hres : P[residual y X X' Y | stateInfo X X'] =ᵐ[P] 0) (hvar : Var[residual y X X' Y; P | stateInfo X X'] =ᵐ[P] fun _ => σε2) (g : Cell) :
    Var[Y; P[|{o | genoOf X X' o = g}]] = cellVar law.ν y σε2 g :=
  trait_cell_variance_proof p hp law P X X' hX y Y hY σε2 hres hvar g

/-- Theorem 3(3), for a residual with mean `0` given both chromosomes' haplotypes and untagged alleles: if the called phase `Ẑ` of a double heterozygote (`true` is cis)
is independent of `Y` given the true phase, with switch error `p_sw ∈ [0, ½)` in both phases, then `E[Y | Ẑ = z]` among double heterozygotes is the finite sum
`calledMean`. -/
theorem trait_called_mean (p : Hap → ℝ) (hp : InteriorSimplex p) (law : ChromLaw Ω p) (P : Measure Ω₀) [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω)
    (hX : TwoChromosomes P law.ν X X') (y : Hap → Ω → Hap → Ω → ℝ) (Y : Ω₀ → ℝ) (hY : Integrable Y P)
    (hres : P[residual y X X' Y | stateInfo X X'] =ᵐ[P] 0) (Zhat : Ω₀ → Bool) (hZ : Measurable Zhat) (psw : ℝ) (hpsw0 : 0 ≤ psw) (hpsw1 : psw < 1 / 2)
    (hcis : IndepFun Zhat Y P[|{o | IsCis (X o).1 (X' o).1}]) (htrans : IndepFun Zhat Y P[|{o | IsTrans (X o).1 (X' o).1}])
    (ecis : (P[|{o | IsCis (X o).1 (X' o).1}]).real {o | Zhat o = false} = psw)
    (etrans : (P[|{o | IsTrans (X o).1 (X' o).1}]).real {o | Zhat o = true} = psw) (z : Bool) :
    ∫ o, Y o ∂P[|{o | genoOf X X' o = (1, 1) ∧ Zhat o = z}] = calledMean law.ν y psw z :=
  trait_called_mean_proof p hp law P X X' hX y Y hY hres Zhat hZ psw hpsw0 hpsw1 hcis htrans ecis etrans z

/-- Theorem 2B(1): if the two chromosomes have the joint law of homogeneous Wright inbreeding with `F ∈ [0, 1)`, and `E[ε | G₁, G₂] = 0`, then `E[Y | G = g]` is the
finite sum `inbredCellMean`. -/
theorem trait_inbred_mean [DecidableEq Ω] (p : Hap → ℝ) (hp : InteriorSimplex p) (law : ChromLaw Ω p) (F : ℝ) (hF0 : 0 ≤ F) (hF1 : F < 1) (P : Measure Ω₀)
    [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω) (hX : Measurable X) (hX' : Measurable X')
    (hlaw : ∀ h ω h' ω', P.real {o | X o = (h, ω) ∧ X' o = (h', ω')} = inbredWeight F law.ν h ω h' ω') (y : Hap → Ω → Hap → Ω → ℝ) (Y : Ω₀ → ℝ)
    (hY : Integrable Y P) (hres : P[residual y X X' Y | genoInfo X X'] =ᵐ[P] 0) (g : Cell) :
    P.real {o | genoOf X X' o = g} = inbredCellProb F p g ∧ 0 < inbredCellProb F p g ∧ ∫ o, Y o ∂P[|{o | genoOf X X' o = g}] = inbredCellMean F law.ν y g :=
  trait_inbred_mean_proof p hp law F hF0 hF1 P X X' hX hX' hlaw y Y hY hres g

/-- Theorem 2B(1), scope note: under inbreeding with `F ∈ [0, 1)` and eq. (exog), `Var(Y | G = g)` is the finite sum `inbredCellVar`. -/
theorem trait_inbred_variance [DecidableEq Ω] (p : Hap → ℝ) (hp : InteriorSimplex p) (law : ChromLaw Ω p) (F : ℝ) (hF0 : 0 ≤ F) (hF1 : F < 1)
    (P : Measure Ω₀) [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω) (hX : Measurable X) (hX' : Measurable X')
    (hlaw : ∀ h ω h' ω', P.real {o | X o = (h, ω) ∧ X' o = (h', ω')} = inbredWeight F law.ν h ω h' ω') (y : Hap → Ω → Hap → Ω → ℝ) (Y : Ω₀ → ℝ)
    (hY : MemLp Y 2 P) (σε2 : ℝ) (hres : P[residual y X X' Y | stateInfo X X'] =ᵐ[P] 0)
    (hvar : Var[residual y X X' Y; P | stateInfo X X'] =ᵐ[P] fun _ => σε2) (g : Cell) :
    Var[Y; P[|{o | genoOf X X' o = g}]] = inbredCellVar F law.ν y σε2 g :=
  trait_inbred_variance_proof p hp law F hF0 hF1 P X X' hX hX' hlaw y Y hY σε2 hres hvar g

/-- Theorem 2B(2): an individual has a subpopulation label `L` with positive weights `π_s`, haplotypes `H`, `H'` that are independent draws from `p⁽ˢ⁾` given `L = s`, and a trait
with `E[Y | L, G₁, G₂] = μ₀⁽ᴸ⁾`. If every genotype cell has positive pooled probability, then `P(L = s | G = g)` is the posterior weight `mixPost`, and `E[Y | G = g]` is
the finite sum `mixCellMean`. -/
theorem trait_mixture_mean {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] (π : S → ℝ) (ps : S → Hap → ℝ) (m0 : S → ℝ)
    (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hps : ∀ s, Simplex (ps s)) (hP : ∀ g, 0 < ∑ s, π s * cellProb (ps s) g) (P : Measure Ω₀) [IsProbabilityMeasure P] (L : Ω₀ → S) (H H' : Ω₀ → Hap) (hL : Measurable L)
    (hH : Measurable H) (hH' : Measurable H') (hlaw : ∀ s h h', P.real {o | L o = s ∧ H o = h ∧ H' o = h'} = π s * (ps s h * ps s h')) (Y : Ω₀ → ℝ)
    (hY : Integrable Y P) (hmean : P[Y | MeasurableSpace.comap (fun o => (L o, geno (H o) (H' o))) ⊤] =ᵐ[P] fun o => m0 (L o)) (g : Cell) :
    (∀ s, (P[|{o | geno (H o) (H' o) = g}]).real {o | L o = s} = mixPost π ps g s) ∧ ∫ o, Y o ∂P[|{o | geno (H o) (H' o) = g}] = mixCellMean π ps m0 g :=
  trait_mixture_mean_proof π ps m0 hπ hπ1 hps hP P L H H' hL hH hH' hlaw Y hY hmean g

/-- The link to Theorems 5A and 5B, for a trait with a finite second moment: the law `Q` of the pair (genotype cell, trait value) of an individual is a probability law
with the Hardy–Weinberg cell probabilities, every moment that is finite for the trait is finite under `Q`, and the cell means and cell variances of `Q` are the
conditional means and variances of the trait. So the samples of Theorems 5A and 5B are samples of this trait. -/
theorem trait_law (p : Hap → ℝ) (hp : InteriorSimplex p) (law : ChromLaw Ω p) (P : Measure Ω₀) [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × Ω)
    (hX : TwoChromosomes P law.ν X X') (Y : Ω₀ → ℝ) (hY : MemLp Y 2 P) (Q : Measure Obs) (hQ : Q = P.map fun o => (genoOf X X' o, Y o)) :
    IsProbabilityMeasure Q ∧ HasGenotypeLaw Q p ∧ (∀ r, MemLp Y r P → MemLp (fun o : Obs => o.2) r Q) ∧
      ∀ g, popMean Q g = ∫ o, Y o ∂P[|{o | genoOf X X' o = g}] ∧ popVar Q g = Var[Y; P[|{o | genoOf X X' o = g}]] :=
  trait_law_proof p hp law P X X' hX Y hY Q hQ

end Trait

/-! ## Theorem 1 -/

/-- Theorem 1, proof: the nine cell means of a chromosome-local additive model `Y = μ₀ + x⁽¹⁾ + x⁽²⁾ + ε` are `2a_h` at the corners, `a_h + a_{h'}` on the edges and the
phase average `θ(a₀₀ + a₁₁) + (1 − θ)(a₀₁ + a₁₀)` at `(1,1)`, where `a_h = μ₀/2 + E[x | h]`. -/
theorem thm1_cell_means (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω] (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (a : Hap → ℝ)
    (ha : ∀ h, a h = μ0 / 2 + (∑ ω, law.ν h ω * x h ω) / p h) (μ : Cell → ℝ) (hμ : μ = cellMean law.ν (addValue μ0 x)) :
    μ (0, 0) = 2 * a (0, 0) ∧ μ (0, 1) = a (0, 0) + a (0, 1) ∧ μ (0, 2) = 2 * a (0, 1) ∧ μ (1, 0) = a (0, 0) + a (1, 0) ∧
      μ (1, 1) = theta p * (a (0, 0) + a (1, 1)) + (1 - theta p) * (a (0, 1) + a (1, 0)) ∧ μ (1, 2) = a (0, 1) + a (1, 1) ∧ μ (2, 0) = 2 * a (1, 0) ∧
      μ (2, 1) = a (1, 0) + a (1, 1) ∧ μ (2, 2) = 2 * a (1, 1) :=
  thm1_cell_means_proof p hp law μ0 x a ha μ hμ

/-- Theorem 1(1): a nine-genotype mean vector arises from some chromosome-local untagged additive architecture (`K ≥ 1` binary untagged variants, any chromosome law with
tag marginal `p`) if and only if it lies in `L_add(θ)`. -/
theorem thm1_exact_subspace (p : Hap → ℝ) (hp : InteriorSimplex p) (μ : Cell → ℝ) :
    (∃ K : ℕ, 1 ≤ K ∧ ∃ (law : ChromLaw (Fin K → Fin 2) p) (μ0 : ℝ) (β : Fin K → ℝ), cellMean law.ν (addValue μ0 (untaggedAdd β)) = μ) ↔ μ ∈ Ladd (theta p) :=
  thm1_exact_subspace_proof p hp μ

/-- Theorem 1(1): `L_add(θ)` is four-dimensional. -/
theorem thm1_dim (θ : ℝ) : Module.finrank ℝ (Ladd θ) = 4 :=
  thm1_dim_proof θ

/-- For `p_h ≥ 0` and `q ∈ [0, 1]` the independent-Bernoulli law is a chromosome law with tag marginal `p`, and its conditional allele frequencies are `q` where `p_h > 0`
(used by Theorem 1(2) and Theorem 4). -/
theorem bernoulliLaw_spec (p : Hap → ℝ) (hp : ∀ h, 0 ≤ p h) {K : ℕ} (q : Fin K → Hap → ℝ)
    (hq : ∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) :
    (∀ h ω, 0 ≤ bernoulliLaw p q h ω) ∧ (∀ h, ∑ ω, bernoulliLaw p q h ω = p h) ∧
      ∀ k h, 0 < p h → condFreq (bernoulliLaw p q) p k h = q k h :=
  bernoulliLaw_spec_proof p hp q hq

/-- Theorem 1(2): every `μ ∈ L_add(θ)` is realized by a single binary untagged additive variant (`K = 1`) with `β_U ≥ 0` and `q_h ∈ [0, 1]`. -/
theorem thm1_single_variant (p : Hap → ℝ) (hp : InteriorSimplex p) (μ : Cell → ℝ) (hμ : μ ∈ Ladd (theta p)) :
    ∃ (μ0 βU : ℝ) (q : Hap → ℝ), 0 ≤ βU ∧ (∀ h, 0 ≤ q h ∧ q h ≤ 1) ∧ cellMean (bernoulliLaw p (fun _ : Fin 1 => q))
        (addValue μ0 (untaggedAdd (fun _ : Fin 1 => βU))) = μ :=
  thm1_single_variant_proof p hp μ hμ

/-- Theorem 1(3): a cis-only (haplotype-additive) model `Y = ∑_h c_h n_h + ε` has diplotype means `c_h + c_{h'}`, its cell means lie in `L_add(θ)`, and `I_AA = 2(c₀₀ +
c₁₁ − c₀₁ − c₁₀)`. -/
theorem thm1_cis_only (p : Hap → ℝ) (hp : InteriorSimplex p) (c : Hap → ℝ) :
    (∀ h h', condExp (tagLaw p) (fun a b => a = h ∧ b = h') (addValue 0 (fun h _ => c h)) = c h + c h') ∧
      cellMean (tagLaw p) (addValue 0 (fun h _ => c h)) ∈ Ladd (theta p) ∧ IAA (cellMean (tagLaw p) (addValue 0 (fun h _ => c h))) =
        2 * (c (0, 0) + c (1, 1) - c (0, 1) - c (1, 0)) :=
  thm1_cis_only_proof p hp c

/-- Theorem 1(3): the cis-only model shares its ordered-diplotype means with the single binary untagged additive variant `μ₀ = 2c_min`, `β_U = c_max − c_min`, `q_h = (c_h
− c_min)/(c_max − c_min)` whenever `c_max > c_min`. -/
theorem thm1_cis_single_variant (p : Hap → ℝ) (hp : InteriorSimplex p) (c : Hap → ℝ)
    (cmin cmax : ℝ) (hmin : IsLeast (Set.range c) cmin) (hmax : IsGreatest (Set.range c) cmax) (hlt : cmin < cmax) :
    (∀ h, 0 ≤ (c h - cmin) / (cmax - cmin) ∧ (c h - cmin) / (cmax - cmin) ≤ 1) ∧ ∀ h h', condExp (bernoulliLaw p (fun _ : Fin 1 => fun k => (c k - cmin) / (cmax - cmin)))
        (fun a b => a = h ∧ b = h') (addValue (2 * cmin) (untaggedAdd (fun _ : Fin 1 => cmax - cmin))) = c h + c h' :=
  thm1_cis_single_variant_proof p hp c cmin cmax hmin hmax hlt

/-- Theorem 1(3): the cis-product interaction `β(b₁⁽¹⁾b₂⁽¹⁾ + b₁⁽²⁾b₂⁽²⁾)` equals, diplotype by diplotype, the mean of a single untagged additive allele confined to
haplotype `11` (`q₁₁ = 1`, `q₀₀ = q₀₁ = q₁₀ = 0`). -/
theorem thm1_cis_product (p : Hap → ℝ) (hp : InteriorSimplex p) (β : ℝ) (h h' : Hap) :
    condExp (bernoulliLaw p (fun _ : Fin 1 => hapVec 0 0 0 1)) (fun a b => a = h ∧ b = h') (addValue 0 (untaggedAdd (fun _ : Fin 1 => β))) =
      β * ((h.1.val : ℝ) * h.2.val + (h'.1.val : ℝ) * h'.2.val) :=
  thm1_cis_product_proof p hp β h h'

/-- Theorem 1(3), last sentence: on `L_add(θ)`, `I_AA` takes arbitrary real values. -/
theorem thm1_IAA_arbitrary (θ t : ℝ) : ∃ μ ∈ Ladd θ, IAA μ = t :=
  thm1_IAA_arbitrary_proof θ t

/-! ## Theorem 2A -/

/-- Theorem 2A, eq. (saturated): the parameterization is saturated. Every nine-cell mean vector has exactly one set of the nine parameters. -/
theorem thm2A_saturated_unique (μ : Cell → ℝ) :
    ∃! c : Fin 9 → ℝ, μ = saturated (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) :=
  thm2A_saturated_unique_proof μ

/-- Theorem 2A, eq. (W-saturated): the five invariants under the saturated parameterization. -/
theorem thm2A_W_saturated (θ μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD : ℝ) (μ : Cell → ℝ) (hμ : μ = saturated μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD) :
    W1 μ = 2 * δ2 ∧ W2 μ = 2 * δ1 ∧ W3 μ = 2 * δ1 + 4 * βDA ∧ W4 μ = 2 * δ2 + 4 * βAD ∧ W5 θ μ = δ1 + δ2 + βAA * (1 - 2 * θ) + βAD + βDA + βDD :=
  thm2A_W_saturated_proof θ μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD μ hμ

/-- Theorem 2A(1), eq. (W5-tilde): `W̃₅(θ) = β_AA(1 − 2θ) + β_DD` under the saturated parameterization, and `W̃₅(θ)` vanishes identically on `L_add(θ)`. -/
theorem thm2A_W5tilde (θ μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD : ℝ) :
    W5tilde θ (saturated μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD) = βAA * (1 - 2 * θ) + βDD ∧ ∀ μ ∈ Ladd θ, W5tilde θ μ = 0 :=
  thm2A_W5tilde_proof θ μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD

/-- Theorem 2A(2), eq. (W5-pure): for pure diploid `G₁G₂` epistasis, `W₁ = ⋯ = W₄ = 0` and `W₅(θ) = W̃₅(θ) = β_AA(1 − 2θ) = −β_AA D/(p₀₀p₁₁ + p₀₁p₁₀)`; `D = 0 ⟺ θ = ½`,
where the model lies in `L_add(½)`; for `D ≠ 0` (and `β_AA ≠ 0`) it lies outside `L_add(θ)`. -/
theorem thm2A_pure (p : Hap → ℝ) (hp : InteriorSimplex p) (μ0 α1 α2 βAA : ℝ) (μ : Cell → ℝ) (hμ : μ = saturated μ0 α1 α2 0 0 βAA 0 0 0) :
    W1 μ = 0 ∧ W2 μ = 0 ∧ W3 μ = 0 ∧ W4 μ = 0 ∧ W5 (theta p) μ = W5tilde (theta p) μ ∧ W5 (theta p) μ = βAA * (1 - 2 * theta p) ∧
      W5 (theta p) μ = -βAA * LD p / (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0)) ∧ (LD p = 0 ↔ theta p = 1 / 2) ∧ (LD p = 0 → μ ∈ Ladd (1 / 2)) ∧
      (LD p ≠ 0 → βAA ≠ 0 → μ ∉ Ladd (theta p)) :=
  thm2A_pure_proof p hp μ0 α1 α2 βAA μ hμ

/-! ## Theorem 2B -/

/-- Theorem 2B(1): under homogeneous Wright inbreeding with `F ∈ [0, 1)`, the cell means of a chromosome-local additive model are unchanged (corners by linearity,
heterozygous cells because they have zero IBD probability), the double-heterozygote cis fraction is still `θ(p)`, and `W(θ_true) = 0`. -/
theorem thm2B_inbreeding_invariance (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (F : ℝ) (hF0 : 0 ≤ F) (hF1 : F < 1) :
    inbredCellMean F law.ν (addValue μ0 x) = cellMean law.ν (addValue μ0 x) ∧ (∑ h, ∑ ω, ∑ h', ∑ ω', if IsCis h h' then inbredWeight F (tagLaw p) h ω h' ω' else 0) /
          (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = (1, 1) then inbredWeight F (tagLaw p) h ω h' ω' else 0) = theta p ∧
      inbredCellMean F law.ν (addValue μ0 x) ∈ Ladd (theta p) :=
  thm2B_inbreeding_invariance_proof p hp law μ0 x F hF0 hF1

/-- Theorem 2B(1): for every valid `F` the diplotype probabilities under inbreeding sum to `1`. -/
theorem thm2B_inbred_law (p : Hap → ℝ) (hp : InteriorSimplex p) (F : ℝ) (hF0 : ∀ h, -p h / (1 - p h) ≤ F) (hF1 : F < 1) :
    (∀ h h', 0 ≤ (1 - F) * (p h * p h') + if h = h' then F * p h else 0) ∧ ∑ h, ∑ h', ((1 - F) * (p h * p h') + if h = h' then F * p h else 0) = 1 :=
  thm2B_inbred_law_proof p hp F hF0 hF1

/-- Theorem 2B(1), eq. (em-fixed): for every valid `F ∈ [max_h(−p_h/(1 − p_h)), 1)` the diplotype probabilities are nonnegative and `p` is a fixed point of the population
HWE-EM step. -/
theorem thm2B_em_fixed_point (p : Hap → ℝ) (hp : InteriorSimplex p) (F : ℝ) (hF0 : ∀ h, -p h / (1 - p h) ≤ F) (hF1 : F < 1) :
    (∀ h, 0 ≤ (1 - F) * p h ^ 2 + F * p h) ∧ emStep (inbredCellProb F p) (theta p) = p :=
  thm2B_em_fixed_point_proof p hp F hF0 hF1

/-- Theorem 2B(1), scope note: under inbreeding with `F ∈ [0, 1)` the variance at the homozygote corner `h` is `σ_ε² + 2(1 + f_h) v_h`, where `f_h = F/((1 − F)p_h + F)`
and `v_h = Var(x | h)`. -/
theorem thm2B_inbred_corner_variance (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (σε2 F : ℝ) (hσε : 0 ≤ σε2) (hF0 : 0 ≤ F) (hF1 : F < 1) (h : Hap) (v : ℝ)
    (hv : v = (∑ ω, law.ν h ω * x h ω ^ 2) / p h - ((∑ ω, law.ν h ω * x h ω) / p h) ^ 2) :
    inbredCellVar F law.ν (addValue μ0 x) σε2 (geno h h) = σε2 + 2 * (1 + F / ((1 - F) * p h + F)) * v :=
  thm2B_inbred_corner_variance_proof p hp law μ0 x σε2 F hF0 hF1 h v hv

/-- Theorem 2B(1), scope note: for `F ∈ [0, 1)`, at the homozygote corner `h`, the probability that an untagged allele `U_k` is heterozygous is multiplied by `1 - f_h`,
where `f_h = F/((1 - F) p_h + F)`. -/
theorem thm2B_inbred_heterozygosity (p : Hap → ℝ) (hp : InteriorSimplex p) {K : ℕ} (law : ChromLaw (Fin K → Fin 2) p) (F : ℝ) (hF0 : 0 ≤ F) (hF1 : F < 1)
    (h : Hap) (k : Fin K) :
    inbredCellMean F law.ν (fun _ ω _ ω' => if (ω k).val + (ω' k).val = 1 then 1 else 0) (geno h h) =
      (1 - F / ((1 - F) * p h + F)) * (2 * condFreq law.ν p k h * (1 - condFreq law.ν p k h)) :=
  thm2B_inbred_heterozygosity_proof p hp law F hF0 hF1 h k

/-- Theorem 2B(1), scope note, for Theorem 3: under inbreeding with `F ∈ [0, 1)` the variance contrast of an additive model differs from `θ(1 - θ) I_AA²/4` by at most a
constant times `F`. Here `v_h` is the variance of one chromosome's untagged value given its haplotype `h`. -/
theorem thm2B_inbred_dVar (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ)
    (σε2 F : ℝ) (hσε : 0 ≤ σε2) (hF0 : 0 ≤ F) (hF1 : F < 1) (v : Hap → ℝ) (hv : ∀ h, v h = (∑ ω, law.ν h ω * x h ω ^ 2) / p h - ((∑ ω, law.ν h ω * x h ω) / p h) ^ 2) :
    |dVar (theta p) (inbredCellVar F law.ν (addValue μ0 x) σε2) - theta p * (1 - theta p) * IAA (cellMean law.ν (addValue μ0 x)) ^ 2 / 4| ≤ F * ∑ h, v h / p h :=
  thm2B_inbred_dVar_proof p hp law μ0 x σε2 F hF0 hF1 v hv

/-- Theorem 2B(1), scope note, for Theorem 4: under inbreeding with `F ∈ [0, 1)` the five invariants of a dominance model differ from the squared-distance sums of eq.
(W-dom) by at most a constant times `F`. -/
theorem thm2B_inbred_domW (p : Hap → ℝ) (hp : InteriorSimplex p) {K : ℕ} (law : ChromLaw (Fin K → Fin 2) p) (μ0 : ℝ) (a d : Fin K → ℝ) (F : ℝ)
    (hF0 : 0 ≤ F) (hF1 : F < 1) (i : Fin 5) :
    |Wvec (theta p) (inbredCellMean F law.ν (domValue μ0 a d)) i - domW (theta p) (fun k h => condFreq law.ν p k h) d i| ≤ F * (∑ k, |d k|) * ∑ h, 1 / p h :=
  thm2B_inbred_domW_proof p hp law μ0 a d F hF0 hF1 i

/-- Theorem 2B(2), eq. (wahlund): for a mixture, with positive weights, of panmictic subpopulations with zero genetic effect inside each, `|W_i(θ)| ≤ 2‖L_i(θ)‖₁ · max_s|μ₀⁽ˢ⁾ − μ̄₀| · Δ_hap` for
all `θ ∈ [0, 1]`, with `‖L₁‖₁ = ⋯ = ‖L₄‖₁ = 4` and `‖L₅(θ)‖₁ = 2` (any upper bounds `M`, `Δ` of the two maxima, where `Δ_hap = max_g TV(π(· | g), π)` compares posterior and prior weights), if every genotype cell has positive pooled probability.
-/
theorem thm2B_wahlund_bound {S : Type*} [Fintype S] (π : S → ℝ) (ps : S → Hap → ℝ) (m0 : S → ℝ) (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) (hps : ∀ s, Simplex (ps s))
    (hP : ∀ g, 0 < ∑ s, π s * cellProb (ps s) g) (M Δ : ℝ) (hM : ∀ s, |m0 s - ∑ s', π s' * m0 s'| ≤ M) (hΔ : ∀ g, tvDist (mixPost π ps g) π ≤ Δ)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∀ i : Fin 5, ∑ g, |Lmat θ i g| = if i = 4 then 2 else 4) ∧ |W1 (mixCellMean π ps m0)| ≤ 2 * 4 * M * Δ ∧ |W2 (mixCellMean π ps m0)| ≤ 2 * 4 * M * Δ ∧
      |W3 (mixCellMean π ps m0)| ≤ 2 * 4 * M * Δ ∧ |W4 (mixCellMean π ps m0)| ≤ 2 * 4 * M * Δ ∧ |W5 θ (mixCellMean π ps m0)| ≤ 2 * 2 * M * Δ :=
  thm2B_wahlund_bound_proof π ps m0 hπ hπ1 hps hP M Δ hM hΔ θ hθ0 hθ1

/-- Theorem 2B(2), example: the equal mixture of `p⁽¹⁾ = (3/8, 1/8, 1/8, 3/8)` and `p⁽²⁾ = (¼, ¼, ¼, ¼)` (both with `f₁ = f₂ = ½`, so `F_ST = 0`) with `μ₀⁽¹⁾ = +1`,
`μ₀⁽²⁾ = −1` has pooled `W₁ = −32/455`. -/
theorem thm2B_wahlund_example :
    freq1 (hapVec (3 / 8) (1 / 8) (1 / 8) (3 / 8)) = 1 / 2 ∧ freq2 (hapVec (3 / 8) (1 / 8) (1 / 8) (3 / 8)) = 1 / 2 ∧
      freq1 (hapVec (1 / 4) (1 / 4) (1 / 4) (1 / 4)) = 1 / 2 ∧ freq2 (hapVec (1 / 4) (1 / 4) (1 / 4) (1 / 4)) = 1 / 2 ∧ W1 (mixCellMean (fun _ : Fin 2 => (1 / 2 : ℝ))
        ![hapVec (3 / 8) (1 / 8) (1 / 8) (3 / 8), hapVec (1 / 4) (1 / 4) (1 / 4) (1 / 4)] ![1, -1]) = -32 / 455 :=
  thm2B_wahlund_example_proof

/-! ## Theorem 3 -/

/-- Theorem 3(1), eq. (dvar): for a chromosome-local additive (or cis-only) model with diplotype-and-allele residual exogeneity and homoscedasticity, all haplotype
variances and `σ_ε²` cancel: `Δ_Var(1,1) = θ(1 − θ) I_AA²/4 ≥ 0`; the four edge variances are corner averages. -/
theorem thm3_variance_identity (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω]
    (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (σε2 : ℝ) (hσε : 0 ≤ σε2) (μ σ2 : Cell → ℝ)
    (hμ : μ = cellMean law.ν (addValue μ0 x)) (hσ : σ2 = cellVar law.ν (addValue μ0 x) σε2) :
    dVar (theta p) σ2 = theta p * (1 - theta p) * IAA μ ^ 2 / 4 ∧ 0 ≤ dVar (theta p) σ2 ∧
      σ2 (0, 1) = (σ2 (0, 0) + σ2 (0, 2)) / 2 ∧ σ2 (1, 0) = (σ2 (0, 0) + σ2 (2, 0)) / 2 ∧
      σ2 (1, 2) = (σ2 (0, 2) + σ2 (2, 2)) / 2 ∧ σ2 (2, 1) = (σ2 (2, 0) + σ2 (2, 2)) / 2 :=
  thm3_variance_identity_proof p hp law μ0 x σε2 μ σ2 hμ hσ

/-- Theorem 3(1) and 3(3): under pure diploid epistasis `Y = f(G₁, G₂) + ε` with a residual of constant variance, `Δ_Var(1,1) ≡ 0` and the phased contrast `Δ_ph = 0`. -/
theorem thm3_pure_diploid (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω] (law : ChromLaw Ω p) (f : Cell → ℝ) (σε2 θ : ℝ) (hσε : 0 ≤ σε2) :
    dVar θ (cellVar law.ν (fun h _ h' _ => f (geno h h')) σε2) = 0 ∧ phaseContrast law.ν (fun h _ h' _ => f (geno h h')) = 0 :=
  thm3_pure_diploid_proof p hp law f σε2 θ

/-- Theorem 3(2): `(1 − 2θ)² + 4θ(1 − θ) = 1`; `θ(1 − θ) I_AA²/4 ≤ I_AA²/16`, and when `I_AA ≠ 0` the maximum `I_AA²/16` is attained exactly at `θ = ½` (`D = 0`). -/
theorem thm3_complementarity (θ I : ℝ) :
    (1 - 2 * θ) ^ 2 + 4 * θ * (1 - θ) = 1 ∧ θ * (1 - θ) * I ^ 2 / 4 ≤ I ^ 2 / 16 ∧ (I ≠ 0 → (θ * (1 - θ) * I ^ 2 / 4 = I ^ 2 / 16 ↔ θ = 1 / 2)) :=
  thm3_complementarity_proof θ I

/-- Theorem 3(3): for every chromosome-local additive (and cis-only) model the phased double-heterozygote contrast is `Δ_ph = I_AA/2`. -/
theorem thm3_phase_contrast (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω] (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) :
    phaseContrast law.ν (addValue μ0 x) = IAA (cellMean law.ν (addValue μ0 x)) / 2 :=
  thm3_phase_contrast_proof p hp law μ0 x

/-- Theorem 3(3), eq. (switch): for additive or cis-only models, under genotype-only phasing with symmetric switch error `p_sw ∈ [0, ½)` and called cis fraction `θ' = θ(1 − p_sw) + (1 − θ)p_sw`, the
called-phase contrast is `θ(1 − θ)(1 − 2p_sw)/(θ'(1 − θ')) · I_AA/2`. -/
theorem thm3_switch_error (p : Hap → ℝ) (hp : InteriorSimplex p) {Ω : Type*} [Fintype Ω] (law : ChromLaw Ω p) (μ0 : ℝ) (x : Hap → Ω → ℝ) (psw : ℝ) (hpsw0 : 0 ≤ psw)
    (hpsw1 : psw < 1 / 2) (θ' : ℝ) (hθ' : θ' = theta p * (1 - psw) + (1 - theta p) * psw) :
    calledMean law.ν (addValue μ0 x) psw true - calledMean law.ν (addValue μ0 x) psw false = theta p * (1 - theta p) * (1 - 2 * psw) / (θ' * (1 - θ')) *
        (IAA (cellMean law.ν (addValue μ0 x)) / 2) :=
  thm3_switch_error_proof p hp law μ0 x psw hpsw0 hpsw1 θ' hθ'

/-- Theorem 3(3): for `θ ∈ (0, 1)`, `p_sw ∈ [0, ½)` and `θ' = θ(1 − p_sw) + (1 − θ)p_sw` the attenuation prefactor obeys `θ(1 − θ)(1 − 2p_sw)/(θ'(1 − θ')) ≤ 1 − 2p_sw`, with equality iff `θ = ½` or `p_sw
= 0`; `θ'(1 − θ') = θ(1 − θ) + p_sw(1 − p_sw)(1 − 2θ)²`. -/
theorem thm3_switch_prefactor (θ psw θ' : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hpsw0 : 0 ≤ psw) (hpsw1 : psw < 1 / 2) (hθ' : θ' = θ * (1 - psw) + (1 - θ) * psw) :
    θ' * (1 - θ') = θ * (1 - θ) + psw * (1 - psw) * (1 - 2 * θ) ^ 2 ∧ θ * (1 - θ) * (1 - 2 * psw) / (θ' * (1 - θ')) ≤ 1 - 2 * psw ∧
      (θ * (1 - θ) * (1 - 2 * psw) / (θ' * (1 - θ')) = 1 - 2 * psw ↔ θ = 1 / 2 ∨ psw = 0) :=
  thm3_switch_prefactor_proof θ psw θ' hθ0 hθ1 hpsw0 hpsw1 hθ'

/-- Theorem 3(3): for a switch error `p_sw ∈ (0, ½)` the attenuation becomes strictly worse as `θ ∈ (0, 1)` departs from `½`. -/
theorem thm3_switch_monotone (θ₁ θ₂ psw : ℝ) (h1 : θ₁ ∈ Set.Ioo (0 : ℝ) 1) (h2 : θ₂ ∈ Set.Ioo (0 : ℝ) 1) (hpsw0 : 0 < psw) (hpsw1 : psw < 1 / 2)
    (h12 : |θ₁ - 1 / 2| < |θ₂ - 1 / 2|) (c : ℝ → ℝ) (hc : ∀ θ, c θ = θ * (1 - psw) + (1 - θ) * psw) :
    θ₂ * (1 - θ₂) * (1 - 2 * psw) / (c θ₂ * (1 - c θ₂)) < θ₁ * (1 - θ₁) * (1 - 2 * psw) / (c θ₁ * (1 - c θ₁)) :=
  thm3_switch_monotone_proof θ₁ θ₂ psw h1 h2 hpsw0 hpsw1 h12 c hc

/-! ## Theorem 4 -/

/-- Theorem 4(1), eq. (W-dom): the invariants of the dominance architecture are the squared-distance sums of the conditional allele frequencies `q_{k,h}`. -/
theorem thm4_W_dom (p : Hap → ℝ) (hp : InteriorSimplex p) {K : ℕ} (law : ChromLaw (Fin K → Fin 2) p) (μ0 : ℝ) (a d : Fin K → ℝ) :
    Wvec (theta p) (cellMean law.ν (domValue μ0 a d)) = domW (theta p) (fun k h => condFreq law.ν p k h) d :=
  thm4_W_dom_proof p hp law μ0 a d

/-- Theorem 4(2): for `θ ∈ [0, 1]`, on `+K_quad(θ)` the five invariants are `≥ 0`, on `−K_quad(θ)` they are `≤ 0`. -/
theorem thm4_uniform_sign (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : Fin 5 → ℝ) :
    (w ∈ KquadPlus θ → ∀ i, 0 ≤ w i) ∧ (-w ∈ KquadPlus θ → ∀ i, w i ≤ 0) :=
  thm4_uniform_sign_proof θ hθ0 hθ1 w

/-- Theorem 4(2), eq. (gram) and Euler's quadrilateral inequality: for `θ ∈ [0, 1]` every `w ∈ K_quad(θ)` has `ℓ₁², ℓ₂² ≥ 0` with `|2w₅| = θℓ₁² + (1 − θ)ℓ₂²`, Gram matrix
`G ⪰ 0` (`e_i² = |w_i|`), and `ℓ₁² + ℓ₂² ≤ e₁² + e₂² + e₃² + e₄²`. -/
theorem thm4_gram (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : Fin 5 → ℝ) (hw : w ∈ Kquad θ) :
    ∃ l1sq l2sq : ℝ, 0 ≤ l1sq ∧ 0 ≤ l2sq ∧ |2 * w 4| = θ * l1sq + (1 - θ) * l2sq ∧ (gramMat |w 0| |w 1| |w 2| |w 3| l1sq l2sq).PosSemidef ∧
      l1sq + l2sq ≤ |w 0| + |w 1| + |w 2| + |w 3| :=
  thm4_gram_proof θ hθ0 hθ1 w hw

/-- Theorem 4(2): for `θ ∈ [0, 1]` a single untagged variant (`K = 1`) with `q ∈ [0, 1]` has a Gram matrix of rank at most `1`. -/
theorem thm4_gram_single (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (q : Fin 1 → Hap → ℝ) (d : Fin 1 → ℝ) (hq : ∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) :
    ∃ l1sq l2sq : ℝ, 0 ≤ l1sq ∧ 0 ≤ l2sq ∧ |2 * domW θ q d 4| = θ * l1sq + (1 - θ) * l2sq ∧
      (gramMat |domW θ q d 0| |domW θ q d 1| |domW θ q d 2| |domW θ q d 3| l1sq l2sq).PosSemidef ∧
      (gramMat |domW θ q d 0| |domW θ q d 1| |domW θ q d 2| |domW θ q d 3| l1sq l2sq).rank ≤ 1 :=
  thm4_gram_single_proof θ hθ0 hθ1 q d hq

/-- Theorem 4(2), converse: for `θ ∈ [0, 1]` every uniform-sign vector satisfying eq. (gram) is the invariant vector of at most three binary same-sign dominant untagged
variants. -/
theorem thm4_gram_converse (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : Fin 5 → ℝ) (hsign : (∀ i, 0 ≤ w i) ∨ (∀ i, w i ≤ 0)) (l1sq l2sq : ℝ) (hl1 : 0 ≤ l1sq) (hl2 : 0 ≤ l2sq)
    (h5 : |2 * w 4| = θ * l1sq + (1 - θ) * l2sq) (hG : (gramMat |w 0| |w 1| |w 2| |w 3| l1sq l2sq).PosSemidef) :
    ∃ (q : Fin 3 → Hap → ℝ) (d : Fin 3 → ℝ), (∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) ∧ ((∀ k, 0 ≤ d k) ∨ (∀ k, d k ≤ 0)) ∧ w = domW θ q d :=
  thm4_gram_converse_proof θ hθ0 hθ1 w hsign l1sq l2sq hl1 hl2 h5 hG

/-- Theorem 4(2): every nine-cell mean vector `μ` with `W(μ) ∈ K_quad(θ)` is realized by at most four untagged variants (three same-sign dominant variants plus one
additive variant). -/
theorem thm4_realize_mean (p : Hap → ℝ) (hp : InteriorSimplex p) (μ : Cell → ℝ) (hμ : Wvec (theta p) μ ∈ Kquad (theta p)) :
    ∃ (q : Fin 4 → Hap → ℝ) (μ0 : ℝ) (a d : Fin 4 → ℝ), (∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) ∧ ((∀ k, 0 ≤ d k) ∨ (∀ k, d k ≤ 0)) ∧ d 3 = 0 ∧
      cellMean (bernoulliLaw p q) (domValue μ0 a d) = μ :=
  thm4_realize_mean_proof p hp μ hμ

/-- Theorem 4(2): condition (gram) implies the triangle bounds behind eq. (triangle) (`ℓ₁ ≤ min(e₁ + e₃, e₂ + e₄)`, `ℓ₂ ≤ min(e₁ + e₂, e₃ + e₄)`) and Euler's inequality
`ℓ₁² + ℓ₂² ≤ ∑ e_i²`. -/
theorem thm4_gram_implies (e1sq e2sq e3sq e4sq l1sq l2sq : ℝ) (he1 : 0 ≤ e1sq) (he2 : 0 ≤ e2sq) (he3 : 0 ≤ e3sq) (he4 : 0 ≤ e4sq) (hl1 : 0 ≤ l1sq) (hl2 : 0 ≤ l2sq)
    (hG : (gramMat e1sq e2sq e3sq e4sq l1sq l2sq).PosSemidef) :
    l1sq ≤ (min (Real.sqrt e1sq + Real.sqrt e3sq) (Real.sqrt e2sq + Real.sqrt e4sq)) ^ 2 ∧
      l2sq ≤ (min (Real.sqrt e1sq + Real.sqrt e2sq) (Real.sqrt e3sq + Real.sqrt e4sq)) ^ 2 ∧ l1sq + l2sq ≤ e1sq + e2sq + e3sq + e4sq :=
  thm4_gram_implies_proof e1sq e2sq e3sq e4sq l1sq l2sq he1 he2 he3 he4 hl1 hl2 hG

/-- Theorem 4(2), eq. (triangle): the min-path quadrilateral bound on `K_quad(θ)`, for `θ ∈ [0, 1]`. -/
theorem thm4_quadrilateral (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : Fin 5 → ℝ) (hw : w ∈ Kquad θ) :
    |2 * w 4| ≤ θ * (min (Real.sqrt |w 0| + Real.sqrt |w 2|) (Real.sqrt |w 1| + Real.sqrt |w 3|)) ^ 2 +
      (1 - θ) * (min (Real.sqrt |w 0| + Real.sqrt |w 1|) (Real.sqrt |w 2| + Real.sqrt |w 3|)) ^ 2 :=
  thm4_quadrilateral_proof θ hθ0 hθ1 w hw

/-- Theorem 4(2), "strictly", for the min-path bound (triangle): at `θ = ½` the vector `(1, 1, 1, 1, 3/2)` satisfies (triangle), and no `ℓ₁², ℓ₂² ≥ 0` satisfy (gram). -/
theorem thm4_triangle_not_gram :
    |2 * (3 / 2 : ℝ)| ≤ 1 / 2 * (min (Real.sqrt 1 + Real.sqrt 1) (Real.sqrt 1 + Real.sqrt 1)) ^ 2 +
        (1 - 1 / 2) * (min (Real.sqrt 1 + Real.sqrt 1) (Real.sqrt 1 + Real.sqrt 1)) ^ 2 ∧
      ¬ ∃ l1sq l2sq : ℝ, 0 ≤ l1sq ∧ 0 ≤ l2sq ∧ |2 * (3 / 2 : ℝ)| = 1 / 2 * l1sq + (1 - 1 / 2) * l2sq ∧ (gramMat 1 1 1 1 l1sq l2sq).PosSemidef :=
  thm4_triangle_not_gram_proof

/-- Theorem 4(2), "strictly", for Euler's inequality: for every `θ ∈ (0, 1)` the vector `(1, 0, 0, 0, θ/2)` has `ℓ₁² = 1`, `ℓ₂² = 0` with `|2w₅| = θℓ₁² + (1 - θ)ℓ₂²` and
`ℓ₁² + ℓ₂² ≤ ∑ e_i²`, and no `ℓ₁², ℓ₂² ≥ 0` satisfy (gram). -/
theorem thm4_euler_not_gram (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (|2 * (θ / 2)| = θ * 1 + (1 - θ) * 0 ∧ (1 : ℝ) + 0 ≤ 1 + 0 + 0 + 0) ∧
      ¬ ∃ l1sq l2sq : ℝ, 0 ≤ l1sq ∧ 0 ≤ l2sq ∧ |2 * (θ / 2)| = θ * l1sq + (1 - θ) * l2sq ∧ (gramMat 1 0 0 0 l1sq l2sq).PosSemidef :=
  thm4_euler_not_gram_proof θ hθ0 hθ1

/-- Theorem 4(2), eq. (euler-half): at `θ = ½`, `2W̃₅(½) = −4 ∑ₖ dₖ ((q_{k,00} + q_{k,11})/2 − (q_{k,01} + q_{k,10})/2)²`, which is `≤ 0` when every `dₖ ≥ 0` and `≥ 0`
when every `dₖ ≤ 0`. -/
theorem thm4_euler_half (p : Hap → ℝ) (hp : InteriorSimplex p) (hθ : theta p = 1 / 2) {K : ℕ} (law : ChromLaw (Fin K → Fin 2) p) (μ0 : ℝ) (a d : Fin K → ℝ) :
    2 * W5tilde (1 / 2) (cellMean law.ν (domValue μ0 a d)) = -4 * ∑ k, d k * ((condFreq law.ν p k (0, 0) + condFreq law.ν p k (1, 1)) / 2 -
          (condFreq law.ν p k (0, 1) + condFreq law.ν p k (1, 0)) / 2) ^ 2 ∧ ((∀ k, 0 ≤ d k) → 2 * W5tilde (1 / 2) (cellMean law.ν (domValue μ0 a d)) ≤ 0) ∧
      ((∀ k, d k ≤ 0) → 0 ≤ 2 * W5tilde (1 / 2) (cellMean law.ν (domValue μ0 a d))) :=
  thm4_euler_half_proof p hp hθ law μ0 a d

/-- Theorem 4(2), last sentences: whenever `D ≠ 0` and `β_AA ≠ 0`, pure diploid `G₁G₂` epistasis has `W₁ = ⋯ = W₄ = 0`, `|2W₅(θ)| = 2|β_AA||1 − 2θ| > 0`, and lies outside
`K_quad(θ)`. -/
theorem thm4_pure_outside (p : Hap → ℝ) (hp : InteriorSimplex p) (μ0 α1 α2 βAA : ℝ) (hD : LD p ≠ 0) (hβ : βAA ≠ 0) :
    |2 * W5 (theta p) (saturated μ0 α1 α2 0 0 βAA 0 0 0)| = 2 * |βAA| * |1 - 2 * theta p| ∧ 0 < 2 * |βAA| * |1 - 2 * theta p| ∧
      Wvec (theta p) (saturated μ0 α1 α2 0 0 βAA 0 0 0) ∉ Kquad (theta p) :=
  thm4_pure_outside_proof p hp μ0 α1 α2 βAA hD hβ

/-- Theorem 4(2), last sentence: for `D ≠ 0` and `β_AA ≠ 0`, no untagged model with dominance deviations of one sign has the nine cell means of pure diploid `G₁G₂`
epistasis. This includes every single variant. -/
theorem thm4_separation (p : Hap → ℝ) (hp : InteriorSimplex p) (hD : LD p ≠ 0) (μ0 α1 α2 βAA : ℝ) (hβ : βAA ≠ 0) {K : ℕ}
    (law : ChromLaw (Fin K → Fin 2) p) (m : ℝ) (a d : Fin K → ℝ) (hd : (∀ k, 0 ≤ d k) ∨ (∀ k, d k ≤ 0)) :
    cellMean law.ν (domValue m a d) ≠ saturated μ0 α1 α2 0 0 βAA 0 0 0 :=
  thm4_separation_proof p hp hD μ0 α1 α2 βAA hβ law m a d hd

/-- Theorem 4(3), `K = 2` unadjusted rhombus: `d = (d, −d)`, `d > 0`, with the rhombus frequencies has `W₁ = ⋯ = W₄ = 0` and `W₅(θ) = d(2θ − 1)`, the invariants of diploid `G₁G₂`
with `β_AA = −d`; yet (for `a = 0`, independent Bernoulli alleles) `Δ_ph = d ≠ 0` and `Δ_Var(1,1) = d²θ(1 − θ) > 0`. -/
theorem thm4_rhombus (p : Hap → ℝ) (hp : InteriorSimplex p) (dd σε2 : ℝ) (hσε : 0 ≤ σε2) (hd : 0 < dd) :
    domW (theta p) rhombusQ ![dd, -dd] = ![0, 0, 0, 0, dd * (2 * theta p - 1)] ∧
      Wvec (theta p) (saturated 0 0 0 0 0 (-dd) 0 0 0) = ![0, 0, 0, 0, dd * (2 * theta p - 1)] ∧ phaseContrast (bernoulliLaw p rhombusQ) (domValue 0 0 ![dd, -dd]) = dd ∧
      dVar (theta p) (cellVar (bernoulliLaw p rhombusQ) (domValue 0 0 ![dd, -dd]) σε2) = dd ^ 2 * theta p * (1 - theta p) ∧ 0 < dd ^ 2 * theta p * (1 - theta p) :=
  thm4_rhombus_proof p hp dd σε2 hd

/-- Theorem 4(3), `K = 3` phase- and `Δ_Var`-blind construction: `μ₀ = ½`, `a = (−1, 0, −1)`, `d = (1, −1, 0)` with frequencies `k3Q` have the ten diplotype means of
`−G₁G₂` and both phased means `−1`. The within-phase genetic variances (`¼` on `{00,11}`, `¾` on `{01,10}`) equal those of the corners, so `Δ_ph = 0` and `Δ_Var(1,1) = 0`
although `W₅(θ) = 2θ − 1`; the edge cells `(1,2)` and `(2,1)` carry genetic variance `5/4`. -/
theorem thm4_K3 (p : Hap → ℝ) (hp : InteriorSimplex p) (σε2 : ℝ) (hσε : 0 ≤ σε2) (ν : Hap → (Fin 3 → Fin 2) → ℝ) (hν : ν = bernoulliLaw p k3Q)
    (y : Hap → (Fin 3 → Fin 2) → Hap → (Fin 3 → Fin 2) → ℝ) (hy : y = domValue (1 / 2) ![-1, 0, -1] ![1, -1, 0]) :
    (∀ h h', condExp ν (fun a b => a = h ∧ b = h') y = -(((geno h h').1.val : ℝ) * (geno h h').2.val)) ∧
      cellMean ν y = saturated 0 0 0 0 0 (-1) 0 0 0 ∧ condExp ν IsCis y = -1 ∧ condExp ν IsTrans y = -1 ∧
      condVar ν IsCis y σε2 = σε2 + 1 / 4 ∧ condVar ν IsTrans y σε2 = σε2 + 3 / 4 ∧ cellVar ν y σε2 (0, 0) = σε2 + 1 / 4 ∧ cellVar ν y σε2 (2, 2) = σε2 + 1 / 4 ∧
      cellVar ν y σε2 (0, 2) = σε2 + 3 / 4 ∧ cellVar ν y σε2 (2, 0) = σε2 + 3 / 4 ∧
      phaseContrast ν y = 0 ∧ dVar (theta p) (cellVar ν y σε2) = 0 ∧ W5 (theta p) (cellMean ν y) = 2 * theta p - 1 ∧
      cellVar ν y σε2 (1, 2) = σε2 + 5 / 4 ∧ cellVar ν y σε2 (2, 1) = σε2 + 5 / 4 :=
  hν ▸ hy ▸ thm4_K3_proof p hp σε2

/-- Theorem 4(3), eq. (k4-id): with haplotype copy counts `n_h`, every diplotype satisfies `2n₁₁ + ½[−1{n₀₀ = 1} + 1{n₀₁ = 1} + 1{n₁₀ = 1} − 1{n₁₁ = 1}] = G₁G₂`. -/
theorem thm4_K4_identity (h h' : Hap) :
    2 * (copyCount h h' (1, 1) : ℝ) + 1 / 2 * (-(if copyCount h h' (0, 0) = 1 then 1 else 0) + (if copyCount h h' (0, 1) = 1 then 1 else 0) +
          (if copyCount h h' (1, 0) = 1 then 1 else 0) - (if copyCount h h' (1, 1) = 1 then 1 else 0)) = ((geno h h').1.val : ℝ) * (geno h h').2.val :=
  thm4_K4_identity_proof h h'

/-- Theorem 4(3), `K ≥ 4`: some model with `K` untagged variants of free dominance signs, each allele a function of the haplotype, equals `G₁G₂` with probability one. -/
theorem thm4_K4_pointwise (p : Hap → ℝ) (hp : InteriorSimplex p) (K : ℕ) (hK : 4 ≤ K) :
    ∃ (q : Fin K → Hap → ℝ) (a d : Fin K → ℝ), (∀ k h, q k h = 0 ∨ q k h = 1) ∧
      ∀ h ω h' ω', bernoulliLaw p q h ω ≠ 0 → bernoulliLaw p q h' ω' ≠ 0 → domValue 0 a d h ω h' ω' = ((geno h h').1.val : ℝ) * (geno h h').2.val :=
  thm4_K4_pointwise_proof p hp K hK

/-- Theorem 4(3), `K = 4`: with the four alleles `U_h = 1{h⁽ᵐ⁾ = h}`, `a = (0, 0, 0, 2)`, `d = (-½, ½, ½, -½)` and the same noise `ε`, the dominance trait equals the
trait `G₁G₂ + ε` with probability one. So haplotypes and trait have the same joint law in the two models. -/
theorem thm4_K4_same_law {Ω₀ : Type*} [MeasurableSpace Ω₀] (p : Hap → ℝ) (hp : InteriorSimplex p) (P : Measure Ω₀) [IsProbabilityMeasure P] (X X' : Ω₀ → Hap × (Fin 4 → Fin 2))
    (hX : TwoChromosomes P (bernoulliLaw p k4Q) X X') (ε : Ω₀ → ℝ) (hε : Measurable ε) (Ydom Yepi : Ω₀ → ℝ)
    (hdom : ∀ o, Ydom o = domValue 0 ![0, 0, 0, 2] ![-1 / 2, 1 / 2, 1 / 2, -1 / 2] (X o).1 (X o).2 (X' o).1 (X' o).2 + ε o)
    (hepi : ∀ o, Yepi o = ((genoOf X X' o).1.val : ℝ) * (genoOf X X' o).2.val + ε o) :
    Ydom =ᵐ[P] Yepi ∧ P.map (fun o => (X o, X' o, Ydom o)) = P.map (fun o => (X o, X' o, Yepi o)) :=
  thm4_K4_same_law_proof p hp P X X' hX ε hε Ydom Yepi hdom hepi

/-! ## Theorem 5A -/

/-- Theorem 5A, given the counts, where every genotype cell has positive probability and the trait has a finite second moment: if every cell count `n_g` is positive, then
given the counts each sample cell mean is unbiased and uncorrelated with the estimate `t` of `θ`, a function of the counts, the estimated `W₅` has mean `W₅(θ) - (t - θ)
I_AA/2`, and its variance is `V_pheno(t)`. -/
theorem thm5A_given_counts (Q : Measure Obs) [IsProbabilityMeasure Q] (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (hL2 : MemLp (fun o : Obs => o.2) 2 Q) (N : ℕ)
    (n : Cell → ℕ) (hn : ∀ g, 1 ≤ n g) (hN : ∑ g, n g = N) (t : (Cell → ℕ) → ℝ) (θ : ℝ) :
    (∀ g, ∫ s, sampleMean s g ∂(sampleLaw Q N)[|countsAre N n] = popMean Q g ∧
        cov[fun s => sampleMean s g - popMean Q g, fun s => t (count s); (sampleLaw Q N)[|countsAre N n]] = 0) ∧
      ∫ s, W5 (t (count s)) (sampleMean s) ∂(sampleLaw Q N)[|countsAre N n] = W5 θ (popMean Q) - (t n - θ) * IAA (popMean Q) / 2 ∧
      Var[fun s => W5 (t (count s)) (sampleMean s); (sampleLaw Q N)[|countsAre N n]] = Vpheno (popVar Q) (t n) (fun g => n g) :=
  thm5A_given_counts_proof Q hQ hL2 N n hn hN t θ

/-- Theorem 5A, exact form for `N ≥ 9`, where every genotype cell has positive probability and the trait has a finite second moment: for every estimate `t` of `θ` that is
a function of the genotype counts, given that no cell is empty, `Var(Ŵ₅(t)) = E[V_pheno(t)] + (I_AA²/4) Var(t)`, without a remainder term. -/
theorem thm5A_exact (Q : Measure Obs) [IsProbabilityMeasure Q] (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (hL2 : MemLp (fun o : Obs => o.2) 2 Q) (N : ℕ)
    (hN : 9 ≤ N) (t : (Cell → ℕ) → ℝ) :
    0 < (sampleLaw Q N).real (filled N) ∧ Var[fun s => W5 (t (count s)) (sampleMean s); (sampleLaw Q N)[|filled N]] =
        ∫ s, Vpheno (popVar Q) (t (count s)) (fun g => count s g) ∂(sampleLaw Q N)[|filled N] +
          IAA (popMean Q) ^ 2 / 4 * Var[fun s => t (count s); (sampleLaw Q N)[|filled N]] :=
  thm5A_exact_proof Q hQ hL2 N hN t

/-- The likelihood of the unphased genotype counts has a maximizer among the haplotype distributions. If no cell is empty, a maximizer has positive frequencies and is a
fixed point of the HWE-EM step at the observed cell frequencies. -/
theorem thm5A_max_likelihood :
    (∀ n : Cell → ℕ, ∃ p, IsMaxLikelihood n p) ∧
      ∀ (n : Cell → ℕ) (p : Hap → ℝ), (∀ g, 1 ≤ n g) → IsMaxLikelihood n p → InteriorSimplex p ∧ emStep (fun g => (n g : ℝ) / ∑ g', (n g' : ℝ)) (theta p) = p :=
  thm5A_max_likelihood_proof

/-- Theorem 5A: given that no cell is empty, the maximum-likelihood estimate of `θ` has mean squared error at most `C/N`, for haplotype frequencies `p` in the interior of
the simplex. The constant `C` depends on `p` and on the choice of the estimate, not on `N ≥ 9` and not on the law of the trait. -/
theorem thm5A_theta_rate (p : Hap → ℝ) (hp : InteriorSimplex p) (phat : (Cell → ℕ) → Hap → ℝ) (hphat : ∀ n, IsMaxLikelihood n (phat n)) :
    ∃ C : ℝ, ∀ (Q : Measure Obs) [IsProbabilityMeasure Q], HasGenotypeLaw Q p → ∀ N : ℕ, 9 ≤ N →
      ∫ s, (theta (phat (count s)) - theta p) ^ 2 ∂(sampleLaw Q N)[|filled N] ≤ C / N :=
  thm5A_theta_rate_proof p hp phat hphat

/-- Theorem 5A, eq. (var-decomp), for a trait with a finite second moment: for the maximum-likelihood estimate of `θ` from the unphased genotype counts, given that no
cell is empty, `Var(Ŵ₅(θ̂)) = V_pheno(θ) + (I_AA²/4) Var(θ̂) + o(1/N)`, where `V_pheno(θ)` is taken at the expected counts `n_g = N P_g`. -/
theorem thm5A_expansion (p : Hap → ℝ) (hp : InteriorSimplex p) (Q : Measure Obs) [IsProbabilityMeasure Q] (hG : HasGenotypeLaw Q p)
    (hL2 : MemLp (fun o : Obs => o.2) 2 Q) (phat : (Cell → ℕ) → Hap → ℝ) (hphat : ∀ n, IsMaxLikelihood n (phat n)) :
    (fun N : ℕ => Var[fun s => W5 (theta (phat (count s))) (sampleMean s); (sampleLaw Q N)[|filled N]] - (Vpheno (popVar Q) (theta p) (fun g => N * cellProb p g) +
          IAA (popMean Q) ^ 2 / 4 * Var[fun s => theta (phat (count s)); (sampleLaw Q N)[|filled N]])) =o[atTop] fun N : ℕ => (N : ℝ)⁻¹ :=
  thm5A_expansion_proof p hp Q hG hL2 phat hphat

/-- Theorem 5A, second formula: the Fisher information matrix of the unphased genotype is positive definite, and given that no cell is empty `Var(θ̂) = ∇θᵀ I(p)⁻¹ ∇θ/N +
o(1/N)` for the maximum-likelihood estimate. -/
theorem thm5A_fisher (p : Hap → ℝ) (hp : InteriorSimplex p) (Q : Measure Obs) [IsProbabilityMeasure Q] (hG : HasGenotypeLaw Q p)
    (phat : (Cell → ℕ) → Hap → ℝ) (hphat : ∀ n, IsMaxLikelihood n (phat n)) :
    (fisherInfo p).PosDef ∧
      (fun N : ℕ => Var[fun s => theta (phat (count s)); (sampleLaw Q N)[|filled N]] - gradient theta p ⬝ᵥ ((fisherInfo p)⁻¹ *ᵥ gradient theta p) / N)
        =o[atTop] fun N : ℕ => (N : ℝ)⁻¹ :=
  thm5A_fisher_proof p hp Q hG phat hphat

/-- The Fisher term of Theorem 5A in closed form: with `u = p₀₀ + p₁₁`, `∇θᵀ I(p)⁻¹ ∇θ = θ²(1 - θ)² (∑_h 1/p_h) / (2((1 - u)(1 - θ) + uθ))`. -/
theorem thm5A_fisher_closed_form (p : Hap → ℝ) (hp : InteriorSimplex p) (u : ℝ) (hu : u = p (0, 0) + p (1, 1)) :
    gradient theta p ⬝ᵥ ((fisherInfo p)⁻¹ *ᵥ gradient theta p) = theta p ^ 2 * (1 - theta p) ^ 2 * (∑ h, 1 / p h) / (2 * ((1 - u) * (1 - theta p) + u * theta p)) :=
  thm5A_fisher_closed_form_proof p hp u hu

/-! ## Theorem 5B -/

/-- Theorem 5B, the meaning of `Σ_W`, where every genotype cell has positive probability and the trait has a finite second moment: for equal cell variances `σ²` and given
positive counts `n`, every linear combination `u · Ŵ(θ)` of the five estimated invariants has variance `σ² uᵀ L(θ) diag(1/n_g) L(θ)ᵀ u`. So at `θ = θ(p)` and
`n_g = N P_g` their covariance matrix is `σ² Σ_W/N`. -/
theorem thm5B_covariance (Q : Measure Obs) [IsProbabilityMeasure Q] (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (hL2 : MemLp (fun o : Obs => o.2) 2 Q) (σ : ℝ)
    (hσ : ∀ g, popVar Q g = σ ^ 2) (N : ℕ) (n : Cell → ℕ) (hn : ∀ g, 1 ≤ n g) (hN : ∑ g, n g = N) (θ : ℝ) (u : Fin 5 → ℝ) :
    Var[fun s => u ⬝ᵥ Wvec θ (sampleMean s); (sampleLaw Q N)[|countsAre N n]] = σ ^ 2 * (u ⬝ᵥ ((Lmat θ * diagonal (fun g => ((n g : ℝ))⁻¹) * (Lmat θ)ᵀ) *ᵥ u)) :=
  thm5B_covariance_proof Q hQ hL2 σ hσ N n hn hN θ u

/-- Theorem 5B, first lines, given that no genotype cell is empty and for a maximum-likelihood estimate `θ̂`: for pure `G₁G₂` epistasis with `β_AA = δ/√N`, finite second moments and equal cell variances `σ² > 0`,
the part `V_θ = (I_AA²/4) Var(θ̂)` is `O(N⁻²)`, the variance of `Ŵ₅(θ̂)` times `N` tends to `N V_pheno(θ)` at `n_g = N P_g`, and the non-centrality `W₅(θ)²/Var(Ŵ₅(θ̂))`
tends to `(δ/σ)² S_{W₅}(p)`. -/
theorem thm5B_local_alternatives (p : Hap → ℝ) (hp : InteriorSimplex p) (δ σ : ℝ) (hσ : 0 < σ) (Q : ℕ → Measure Obs) [∀ N, IsProbabilityMeasure (Q N)]
    (hG : ∀ N, HasGenotypeLaw (Q N) p) (hL2 : ∀ N, MemLp (fun o : Obs => o.2) 2 (Q N)) (μ0 α1 α2 : ℕ → ℝ)
    (hmean : ∀ N : ℕ, popMean (Q N) = saturated (μ0 N) (α1 N) (α2 N) 0 0 (δ / Real.sqrt N) 0 0 0) (hvar : ∀ N g, popVar (Q N) g = σ ^ 2)
    (phat : (Cell → ℕ) → Hap → ℝ) (hphat : ∀ n, IsMaxLikelihood n (phat n)) :
    ((fun N : ℕ => IAA (popMean (Q N)) ^ 2 / 4 * Var[fun s => theta (phat (count s)); (sampleLaw (Q N) N)[|filled N]]) =O[atTop] fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) ∧
      Tendsto (fun N : ℕ => N * Var[fun s => W5 (theta (phat (count s))) (sampleMean s); (sampleLaw (Q N) N)[|filled N]]) atTop (𝓝 (σ ^ 2 * VphenoN p)) ∧
      Tendsto (fun N : ℕ => W5 (theta p) (popMean (Q N)) ^ 2 /
        Var[fun s => W5 (theta (phat (count s))) (sampleMean s); (sampleLaw (Q N) N)[|filled N]]) atTop (𝓝 ((δ / σ) ^ 2 * SW5 p)) :=
  thm5B_local_alternatives_proof p hp δ σ hσ Q hG hL2 μ0 α1 α2 hmean hvar phat hphat

/-- Theorem 5B(1), eq. (SW5): every corner singularity cancels, `S_{W₅}(p) = 4D²/((p₀₀ + p₁₁)² + (p₀₁ + p₁₀)²)`. -/
theorem thm5B_SW5 (p : Hap → ℝ) (hp : InteriorSimplex p) :
    SW5 p = 4 * LD p ^ 2 / ((p (0, 0) + p (1, 1)) ^ 2 + (p (0, 1) + p (1, 0)) ^ 2) :=
  thm5B_SW5_proof p hp

/-- Theorem 5B(1), eq. (SW5): on the closed simplex the closed form is `≤ ¼`, with equality exactly at the complete-LD points `(½, 0, 0, ½)` and `(0, ½, ½, 0)`. -/
theorem thm5B_SW5_bound (p : Hap → ℝ) (hp : Simplex p) :
    4 * LD p ^ 2 / ((p (0, 0) + p (1, 1)) ^ 2 + (p (0, 1) + p (1, 0)) ^ 2) ≤ 1 / 4 ∧ (4 * LD p ^ 2 / ((p (0, 0) + p (1, 1)) ^ 2 + (p (0, 1) + p (1, 0)) ^ 2) = 1 / 4 ↔
        p = hapVec (1 / 2) 0 0 (1 / 2) ∨ p = hapVec 0 (1 / 2) (1 / 2) 0) :=
  thm5B_SW5_bound_proof p hp

/-- Theorem 5B(1): the supremum of `S_{W₅}` over the interior of the simplex is `¼`, and its closed form is continuous on the closed simplex. -/
theorem thm5B_SW5_sup :
    IsLUB (SW5 '' {p | InteriorSimplex p}) (1 / 4) ∧
      ContinuousOn (fun p : Hap → ℝ => 4 * LD p ^ 2 / ((p (0, 0) + p (1, 1)) ^ 2 + (p (0, 1) + p (1, 0)) ^ 2)) {p | Simplex p} :=
  thm5B_SW5_sup_proof

/-- Theorem 5B(1): along the equal-MAF symmetric slice (`f₁ = f₂ = ½`, squared correlation `r²`), `S_{W₅} = r²/(2(1 + r²))`, which increases strictly in `r²` to `¼` at
`r² = 1`. -/
theorem thm5B_SW5_slice (r : ℝ) (hr0 : -1 < r) (hr1 : r < 1) :
    InteriorSimplex (symP r) ∧ freq1 (symP r) = 1 / 2 ∧ freq2 (symP r) = 1 / 2 ∧ LD (symP r) ^ 2 /
          (freq1 (symP r) * (1 - freq1 (symP r)) * freq2 (symP r) * (1 - freq2 (symP r))) = r ^ 2 ∧ SW5 (symP r) = r ^ 2 / (2 * (1 + r ^ 2)) ∧
      StrictMonoOn (fun t : ℝ => t / (2 * (1 + t))) (Set.Icc 0 1) ∧ (fun t : ℝ => t / (2 * (1 + t))) 1 = 1 / 4 :=
  thm5B_SW5_slice_proof r hr0 hr1

/-- Theorem 5B: for every interior `p` the matrix `Σ_W(p)` is positive definite, so its inverse is a real inverse, and `S_quad(p)` is a minimum: some vector of the cone
`K_quad(θ)` attains it. -/
theorem thm5B_Squad_attained (p : Hap → ℝ) (hp : InteriorSimplex p) :
    (SigmaW p).PosDef ∧ IsLeast ((fun w => (vEpi (theta p) - w) ⬝ᵥ ((SigmaW p)⁻¹ *ᵥ (vEpi (theta p) - w))) '' Kquad (theta p)) (Squad p) :=
  thm5B_Squad_attained_proof p hp

/-- Theorem 5B(2), eq. (Squad-sym): on the equal-MAF four-haplotype slice, `S_quad(r) = r²(1 − r)²/(4(5r² + 2r + 1))` for `r ∈ (0, 1)`, and `S_quad = 0` at `r = 0`. -/
theorem thm5B_Squad_slice (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Squad (symP r) = r ^ 2 * (1 - r) ^ 2 / (4 * (5 * r ^ 2 + 2 * r + 1)) ∧ Squad (symP 0) = 0 :=
  thm5B_Squad_slice_proof r hr0 hr1

/-- Theorem 5B(2): the closed form vanishes at `r = 0` and `r = 1` and is uniquely maximized on `(0, 1)` at a root `r*` of `5r³ + 3r² + r − 1 = 0`; `r* ≈ 0.3634909`, `r*²
≈ 0.1321256`, `S*_quad ≈ 0.0056050`, and the global supremum `1/64` of part (3) is `≈ 2.788` times this peak value. -/
theorem thm5B_Squad_slice_peak (S : ℝ → ℝ) (hS : S = fun r => r ^ 2 * (1 - r) ^ 2 / (4 * (5 * r ^ 2 + 2 * r + 1))) :
    S 0 = 0 ∧ S 1 = 0 ∧ ∃! rs : ℝ, 0 < rs ∧ rs < 1 ∧ 5 * rs ^ 3 + 3 * rs ^ 2 + rs - 1 = 0 ∧
      (∀ r, 0 < r → r < 1 → r ≠ rs → S r < S rs) ∧ 0.36349085 < rs ∧ rs < 0.36349095 ∧ 0.13212555 < rs ^ 2 ∧ rs ^ 2 < 0.13212565 ∧
      0.00560495 < S rs ∧ S rs < 0.00560505 ∧ 2.7875 < (1 / 64) / S rs ∧ (1 / 64) / S rs < 2.7885 :=
  hS ▸ thm5B_Squad_slice_peak_proof

/-- Theorem 5B(2): on the equal-MAF four-haplotype slice `S_quad` tends to `0` as `r → 1`. -/
theorem thm5B_Squad_slice_limit : Tendsto (fun r : ℝ => Squad (symP r)) (𝓝[<] 1) (𝓝 0) :=
  thm5B_Squad_slice_limit_proof

/-- Theorem 5B(3), eq. (Squad-global): for every interior `p`, `S_quad(p) ≤ (1/64)(|1 − 2θ|/max(θ, 1 − θ))² ≤ 1/64`. -/
theorem thm5B_Squad_global (p : Hap → ℝ) (hp : InteriorSimplex p) :
    Squad p ≤ 1 / 64 * (|1 - 2 * theta p| / max (theta p) (1 - theta p)) ^ 2 ∧ 1 / 64 * (|1 - 2 * theta p| / max (theta p) (1 - theta p)) ^ 2 ≤ 1 / 64 :=
  thm5B_Squad_global_proof p hp

/-- Theorem 5B(3): the supremum `1/64` is approached continuously from the interior along `p_ε = (½ − ε, ¼, ¼, ε)`, so `sup_{int Δ₃} S_quad = 1/64`; `S*_{W₅}/S*_quad =
16`. -/
theorem thm5B_Squad_sup :
    IsLUB (Squad '' {p | InteriorSimplex p}) (1 / 64) ∧ Filter.Tendsto (fun ε : ℝ => Squad (hapVec (1 / 2 - ε) (1 / 4) (1 / 4) ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 64)) ∧ (∀ ε : ℝ, 0 < ε → ε < 1 / 8 → InteriorSimplex (hapVec (1 / 2 - ε) (1 / 4) (1 / 4) ε)) ∧
      (1 / 4 : ℝ) / (1 / 64) = 16 :=
  thm5B_Squad_sup_proof

/-- Theorem 5B(3): the supremum `1/64` is attained only as a boundary supremum, uniquely up to allele relabeling at `(½, ¼, ¼, 0)`: every convergent sequence of interior
haplotype distributions along which `S_quad → 1/64` converges to one of the four relabelings of `(½, ¼, ¼, 0)`. -/
theorem thm5B_Squad_unique (ps : ℕ → Hap → ℝ) (p : Hap → ℝ) (hint : ∀ n, InteriorSimplex (ps n)) (hp : Filter.Tendsto ps Filter.atTop (nhds p))
    (hlim : Filter.Tendsto (fun n => Squad (ps n)) Filter.atTop (nhds (1 / 64))) :
    p = hapVec (1 / 2) (1 / 4) (1 / 4) 0 ∨ p = hapVec 0 (1 / 4) (1 / 4) (1 / 2) ∨ p = hapVec (1 / 4) (1 / 2) 0 (1 / 4) ∨ p = hapVec (1 / 4) 0 (1 / 2) (1 / 4) :=
  thm5B_Squad_unique_proof ps p hint hp hlim

/-- Theorem 5B(3): at `p* = (½, ¼, ¼, 0)` both minor allele frequencies are `¼`, `|D| = 1/16`, `r² = 1/9`, `|D'| = 1` and `θ = 0`. For `D < 0` the normalization of `D'`
is `min(f₁f₂, (1 - f₁)(1 - f₂))`. -/
theorem thm5B_pstar (ps : Hap → ℝ) (hps : ps = hapVec (1 / 2) (1 / 4) (1 / 4) 0) :
    freq1 ps = 1 / 4 ∧ freq2 ps = 1 / 4 ∧ LD ps = -(1 / 16) ∧ LD ps ^ 2 / (freq1 ps * (1 - freq1 ps) * freq2 ps * (1 - freq2 ps)) = 1 / 9 ∧
      |LD ps| / min (freq1 ps * freq2 ps) ((1 - freq1 ps) * (1 - freq2 ps)) = 1 ∧ theta ps = 0 :=
  thm5B_pstar_proof ps hps

/-- Theorem 5B(4): at `f₁ = f₂ = ½`, `D = 0`, `P₁₁ = ¼` and the corners have probability `1/16`; the variance factors are `16` (heteroscedasticity-immune `Δ_Var(1,1)`)
and `32/3` (pooled baseline), and with `Δ_Var = I_AA²/16` the quotients `N(Δ_Var/σ²)²/16` and `N(Δ_Var/σ²)²/(32/3)` are `N(I_AA/σ)⁴/4096` and `3N(I_AA/σ)⁴/8192`. -/
theorem thm5B_variance_channel :
    cellProb (symP 0) (1, 1) = 1 / 4 ∧ cellProb (symP 0) (0, 0) = 1 / 16 ∧ cellProb (symP 0) (0, 2) = 1 / 16 ∧ cellProb (symP 0) (2, 0) = 1 / 16 ∧
      cellProb (symP 0) (2, 2) = 1 / 16 ∧ 2 / cellProb (symP 0) (1, 1) + 4 * (1 / 2 / 2) ^ 2 * (2 / cellProb (symP 0) (0, 0)) = 16 ∧
      2 / (1 / 4 : ℝ) + 2 / (3 / 4) = 32 / 3 ∧ ∀ N I σ : ℝ, σ ≠ 0 → N * ((1 / 2 * (1 - 1 / 2) * I ^ 2 / 4) / σ ^ 2) ^ 2 / 16 = N * (I / σ) ^ 4 / 4096 ∧
        N * ((1 / 2 * (1 - 1 / 2) * I ^ 2 / 4) / σ ^ 2) ^ 2 / (32 / 3) = 3 * N * (I / σ) ^ 4 / 8192 :=
  thm5B_variance_channel_proof

/-- Theorem 5B(4), the sample variances, where every genotype cell has positive probability and the trait has a finite fourth moment: given counts `n_g ≥ 2`, the sample
variance `s²_g` has mean `σ_g²` and variance `2σ_g⁴/(n_g - 1) + κ_g/n_g`, where `κ_g` is the fourth-moment excess, and sample variances of different cells are
uncorrelated. For a normal law `κ_g = 0`. -/
theorem thm5B_sample_variance (Q : Measure Obs) [IsProbabilityMeasure Q] (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (hL4 : MemLp (fun o : Obs => o.2) 4 Q) (N : ℕ)
    (n : Cell → ℕ) (hn : ∀ g, 2 ≤ n g) (hN : ∑ g, n g = N) (g : Cell) :
    ∫ s, sampleVar s g ∂(sampleLaw Q N)[|countsAre N n] = popVar Q g ∧
      Var[fun s => sampleVar s g; (sampleLaw Q N)[|countsAre N n]] = 2 * popVar Q g ^ 2 / ((n g : ℝ) - 1) + popExcess Q g / n g ∧
      ∀ g', g' ≠ g → cov[fun s => sampleVar s g, fun s => sampleVar s g'; (sampleLaw Q N)[|countsAre N n]] = 0 :=
  thm5B_sample_variance_proof Q hQ hL4 N n hn hN g

/-- Theorem 5B(4), the Gaussian reference, with the same conditions: if the trait is normal within cell `g`, the fourth-moment excess is `0`, and given counts `n_g ≥ 2`,
`Var(s²_g) = 2σ_g⁴/(n_g - 1)`. -/
theorem thm5B_normal_cell (Q : Measure Obs) [IsProbabilityMeasure Q] (hQ : ∀ g, 0 < Q.real {o | o.1 = g}) (hL4 : MemLp (fun o : Obs => o.2) 4 Q) (N : ℕ)
    (n : Cell → ℕ) (hn : ∀ g, 2 ≤ n g) (hN : ∑ g, n g = N) (g : Cell) (m : ℝ) (v : NNReal) (hnormal : cellLaw Q g = gaussianReal m v) :
    popExcess Q g = 0 ∧ Var[fun s => sampleVar s g; (sampleLaw Q N)[|countsAre N n]] = 2 * popVar Q g ^ 2 / ((n g : ℝ) - 1) :=
  thm5B_normal_cell_proof Q hQ hL4 N n hn hN g m v hnormal

/-- Theorem 5B(4): additive models with `D = 0`, `f₁ = f₂ = ½`, finite fourth moments and `N^{1/4} I_AA → c`, cell variances tending to `σ² > 0`, fourth-moment excess tending to `0`, and counts
with `n_g/N → P_g`. The contrast `s²₁₁ - ¼(s²₀₀ + s²₂₂ + s²₀₂ + s²₂₀)` has mean `Δ_Var(1, 1) = I_AA²/16` for all large `N`, its variance times `N` tends to `16σ⁴`, and
its non-centrality tends to `(c/σ)⁴/4096`, the limit of `N (I_AA/σ)⁴/4096`. -/
theorem thm5B_variance_channel_law {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (law : ∀ N, ChromLaw (Ω N) (symP 0)) (μ0 : ℕ → ℝ) (x : ∀ N, Hap → Ω N → ℝ) (σε2 : ℕ → ℝ) (hσε : ∀ N, 0 ≤ σε2 N)
    (Q : ℕ → Measure Obs) [∀ N, IsProbabilityMeasure (Q N)] (hG : ∀ N, HasGenotypeLaw (Q N) (symP 0)) (hL4 : ∀ N, MemLp (fun o : Obs => o.2) 4 (Q N))
    (hmean : ∀ N, popMean (Q N) = cellMean (law N).ν (addValue (μ0 N) (x N))) (hvar : ∀ N, popVar (Q N) = cellVar (law N).ν (addValue (μ0 N) (x N)) (σε2 N))
    (c σ : ℝ) (hσ : 0 < σ) (hI : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ) * IAA (popMean (Q N))) atTop (𝓝 c))
    (hvarlim : ∀ g, Tendsto (fun N => popVar (Q N) g) atTop (𝓝 (σ ^ 2))) (hexcess : ∀ g, Tendsto (fun N => popExcess (Q N) g) atTop (𝓝 0))
    (n : ℕ → Cell → ℕ) (hN : ∀ N, ∑ g, n N g = N) (hn : ∀ g, Tendsto (fun N : ℕ => (n N g : ℝ) / N) atTop (𝓝 (cellProb (symP 0) g))) :
    (∀ᶠ N in atTop, ∫ s, dVar (1 / 2) (sampleVar s) ∂(sampleLaw (Q N) N)[|countsAre N (n N)] = IAA (popMean (Q N)) ^ 2 / 16) ∧
      Tendsto (fun N : ℕ => N * Var[fun s => dVar (1 / 2) (sampleVar s); (sampleLaw (Q N) N)[|countsAre N (n N)]]) atTop (𝓝 (16 * σ ^ 4)) ∧
      Tendsto (fun N : ℕ => (∫ s, dVar (1 / 2) (sampleVar s) ∂(sampleLaw (Q N) N)[|countsAre N (n N)]) ^ 2 /
        Var[fun s => dVar (1 / 2) (sampleVar s); (sampleLaw (Q N) N)[|countsAre N (n N)]]) atTop (𝓝 ((c / σ) ^ 4 / 4096)) :=
  thm5B_variance_channel_law_proof law μ0 x σε2 hσε Q hG hL4 hmean hvar c σ hσ hI hvarlim hexcess n hN hn

/-- Theorem 5B(4), pooled baseline: if in addition the eight cells other than `(1, 1)` have equal variances for each `N`, the contrast of `s²₁₁` with the pooled variance
of the eight cells has the same mean `I_AA²/16` for all large `N`, its variance times `N` tends to `(32/3)σ⁴`, and its non-centrality tends to `3(c/σ)⁴/8192`. -/
theorem thm5B_pooled_channel_law {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (law : ∀ N, ChromLaw (Ω N) (symP 0)) (μ0 : ℕ → ℝ) (x : ∀ N, Hap → Ω N → ℝ) (σε2 : ℕ → ℝ) (hσε : ∀ N, 0 ≤ σε2 N)
    (Q : ℕ → Measure Obs) [∀ N, IsProbabilityMeasure (Q N)] (hG : ∀ N, HasGenotypeLaw (Q N) (symP 0)) (hL4 : ∀ N, MemLp (fun o : Obs => o.2) 4 (Q N))
    (hmean : ∀ N, popMean (Q N) = cellMean (law N).ν (addValue (μ0 N) (x N))) (hvar : ∀ N, popVar (Q N) = cellVar (law N).ν (addValue (μ0 N) (x N)) (σε2 N))
    (hbase : ∀ N g, g ≠ (1, 1) → popVar (Q N) g = popVar (Q N) (0, 0))
    (c σ : ℝ) (hσ : 0 < σ) (hI : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ) * IAA (popMean (Q N))) atTop (𝓝 c))
    (hvarlim : ∀ g, Tendsto (fun N => popVar (Q N) g) atTop (𝓝 (σ ^ 2))) (hexcess : ∀ g, Tendsto (fun N => popExcess (Q N) g) atTop (𝓝 0))
    (n : ℕ → Cell → ℕ) (hN : ∀ N, ∑ g, n N g = N) (hn : ∀ g, Tendsto (fun N : ℕ => (n N g : ℝ) / N) atTop (𝓝 (cellProb (symP 0) g))) :
    (∀ᶠ N in atTop, ∫ s, (sampleVar s (1, 1) - pooledVar s) ∂(sampleLaw (Q N) N)[|countsAre N (n N)] = IAA (popMean (Q N)) ^ 2 / 16) ∧
      Tendsto (fun N : ℕ => N * Var[fun s => sampleVar s (1, 1) - pooledVar s; (sampleLaw (Q N) N)[|countsAre N (n N)]]) atTop (𝓝 (32 / 3 * σ ^ 4)) ∧
      Tendsto (fun N : ℕ => (∫ s, (sampleVar s (1, 1) - pooledVar s) ∂(sampleLaw (Q N) N)[|countsAre N (n N)]) ^ 2 /
        Var[fun s => sampleVar s (1, 1) - pooledVar s; (sampleLaw (Q N) N)[|countsAre N (n N)]]) atTop (𝓝 (3 * (c / σ) ^ 4 / 8192)) :=
  thm5B_pooled_channel_law_proof law μ0 x σε2 hσε Q hG hL4 hmean hvar hbase c σ hσ hI hvarlim hexcess n hN hn

/-! ## Theorem 6 -/

/-- Theorem 6: across ancestries with a conserved pure diploid `β_AA G₁G₂`, every ancestry with `D_a ≠ 0` identifies `β_AA = W₅⁽ᵃ⁾(θ_a)/(1 − 2θ_a)`; for positive weights
the sum of the constants `S_{W₅}` is positive as soon as one ancestry has `D_a ≠ 0`; ancestry-specific untagged additive architectures give `W₅⁽ᵃ⁾ = 0`. -/
theorem thm6_multi_ancestry {A : Type*} [Fintype A] (ps : A → Hap → ℝ) (hps : ∀ a, InteriorSimplex (ps a)) (w : A → ℝ) (hw : ∀ a, 0 < w a) (μ0 α1 α2 : A → ℝ) (βAA : ℝ) :
    (∀ a, LD (ps a) ≠ 0 → W5 (theta (ps a)) (saturated (μ0 a) (α1 a) (α2 a) 0 0 βAA 0 0 0) / (1 - 2 * theta (ps a)) = βAA) ∧
      ((∃ a, LD (ps a) ≠ 0) → 0 < ∑ a, w a * SW5 (ps a)) ∧ ∀ a (K : ℕ) (law : ChromLaw (Fin K → Fin 2) (ps a)) (m : ℝ) (β : Fin K → ℝ),
        W5 (theta (ps a)) (cellMean law.ν (addValue m (untaggedAdd β))) = 0 :=
  thm6_multi_ancestry_proof ps hps w hw μ0 α1 α2 βAA

/-- Theorem 6(2): two ancestries with `D_a ≠ 0` and `D_b ≠ 0` and a conserved pure diploid interaction have equal quotients `W₅/(1 - 2θ) = β_AA`. -/
theorem thm6_two_ancestries (pa pb : Hap → ℝ) (ha : InteriorSimplex pa) (hb : InteriorSimplex pb) (hDa : LD pa ≠ 0) (hDb : LD pb ≠ 0) (μa α1a α2a μb α1b α2b βAA : ℝ) :
    W5 (theta pa) (saturated μa α1a α2a 0 0 βAA 0 0 0) / (1 - 2 * theta pa) = βAA ∧ W5 (theta pb) (saturated μb α1b α2b 0 0 βAA 0 0 0) / (1 - 2 * theta pb) = βAA :=
  thm6_two_ancestries_proof pa pb ha hb hDa hDb μa α1a α2a μb α1b α2b βAA

/-- Theorem 6(1), parenthetical: under ancestry-specific dominance cones the constant `S_quad` is nonnegative, positive whenever `D ≠ 0`, and for positive weights the sum
`∑ₐ w_a S_quad(p⁽ᵃ⁾)` is positive as soon as one ancestry has `D_a ≠ 0`. The non-centralities, with the factor `(β_AA/σ_a)²`, stand in `thm6_noncentrality_pos`. -/
theorem thm6_Squad_pos {A : Type*} [Fintype A] (ps : A → Hap → ℝ) (hps : ∀ a, InteriorSimplex (ps a)) (w : A → ℝ) (hw : ∀ a, 0 < w a) :
    (∀ a, 0 ≤ Squad (ps a)) ∧ (∀ a, LD (ps a) ≠ 0 → 0 < Squad (ps a)) ∧ ((∃ a, LD (ps a) ≠ 0) → 0 < ∑ a, w a * Squad (ps a)) :=
  thm6_Squad_pos_proof ps hps w hw

/-- Theorem 6(1): independent cohorts with total size `N_tot > 0`, weights `w_a ≥ 0`, noise `σ_a > 0` and a conserved effect `β_AA ≠ 0`. If one ancestry with `D_a ≠ 0`
has a positive weight, the summed non-centralities `N_tot ∑ w_a (β_AA/σ_a)² S_{W₅}` and `N_tot ∑ w_a (β_AA/σ_a)² S_quad` are positive. -/
theorem thm6_noncentrality_pos {A : Type*} [Fintype A] (ps : A → Hap → ℝ) (hps : ∀ a, InteriorSimplex (ps a)) (w σ : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hσ : ∀ a, 0 < σ a) (Ntot βAA : ℝ) (hN : 0 < Ntot) (hβ : βAA ≠ 0) (hinf : ∃ a, LD (ps a) ≠ 0 ∧ 0 < w a) :
    0 < Ntot * ∑ a, w a * ((βAA / σ a) ^ 2 * SW5 (ps a)) ∧ 0 < Ntot * ∑ a, w a * ((βAA / σ a) ^ 2 * Squad (ps a)) :=
  thm6_noncentrality_pos_proof ps hps w σ hw hσ Ntot βAA hN hβ hinf

end PhantomEpistasis
