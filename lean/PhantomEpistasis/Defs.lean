-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Definitions

All definitions that the statements use, in one file: the two-locus model with finite sums (`Model`), phase, inbreeding and mixtures (`Population`), the dominance cone
and the non-centralities (`Cone`), a trait on a probability space (`Trait`), and a sample of `N` individuals with its statistics and estimators (`Sample`). No step of a
proof is built into these definitions.

If a comment does not say otherwise, all four haplotype frequencies are positive. Conditional probabilities, means and variances are meant for conditions of positive
probability, and sample means and sample variances for at least one and at least two individuals. Outside the range for which a definition is meant, Lean still gives a
value: `0` for a quotient by zero, for a mean or a variance that is not finite, for a derivative that does not exist, for the inverse of a singular matrix and for the
infimum of a set that is empty or has no lower bound. The law given an event of probability `0` is the zero measure.
-/

@[expose] public noncomputable section

namespace PhantomEpistasis

open Finset Matrix MeasureTheory ProbabilityTheory

/-! ## Haplotypes, genotypes, haplotype frequencies -/

/-- A two-locus tag haplotype `h = (b₁, b₂) ∈ {0,1}²`; the paper's `00, 01, 10, 11` are `(0,0), (0,1), (1,0), (1,1)`. -/
abbrev Hap := Fin 2 × Fin 2

/-- A diploid genotype cell `(g₁, g₂) ∈ {0,1,2}²` (allele counts at the two tag markers). -/
abbrev Cell := Fin 3 × Fin 3

/-- The genotype `(G₁, G₂) = (b₁⁽¹⁾ + b₁⁽²⁾, b₂⁽¹⁾ + b₂⁽²⁾)` of the ordered diplotype `(h, h')`. -/
def geno (h h' : Hap) : Cell := (⟨h.1.val + h'.1.val, Nat.lt_succ_of_le (Nat.add_le_add (Nat.le_of_lt_succ h.1.isLt) (Nat.le_of_lt_succ h'.1.isLt))⟩,
   ⟨h.2.val + h'.2.val, Nat.lt_succ_of_le (Nat.add_le_add (Nat.le_of_lt_succ h.2.isLt) (Nat.le_of_lt_succ h'.2.isLt))⟩)

/-- The function on haplotypes with values `a, b, c, e` at `00, 01, 10, 11` (the paper's vector notation `(q₀₀, q₀₁, q₁₀, q₁₁)`). -/
def hapVec (a b c e : ℝ) : Hap → ℝ := fun h => if h = (0, 0) then a else if h = (0, 1) then b else if h = (1, 0) then c else e

/-- Haplotype copy count `n_k = 1{h = k} + 1{h' = k}` of the ordered diplotype `(h, h')`. -/
def copyCount (h h' k : Hap) : ℕ := (if h = k then 1 else 0) + (if h' = k then 1 else 0)

/-- Haplotype frequencies in the interior of the simplex `Δ₃`: `p_h > 0`, `∑ p_h = 1`. -/
def InteriorSimplex (p : Hap → ℝ) : Prop := (∀ h, 0 < p h) ∧ ∑ h, p h = 1

/-- Haplotype frequencies in the closed simplex `Δ₃`. -/
def Simplex (p : Hap → ℝ) : Prop := (∀ h, 0 ≤ p h) ∧ ∑ h, p h = 1

/-- Linkage disequilibrium `D = p₀₀ p₁₁ − p₀₁ p₁₀`. -/
def LD (p : Hap → ℝ) : ℝ := p (0, 0) * p (1, 1) - p (0, 1) * p (1, 0)

/-- The double-heterozygote cis-phase probability `θ = p₀₀p₁₁ / (p₀₀p₁₁ + p₀₁p₁₀)` (eq. theta), for a positive denominator. -/
noncomputable def theta (p : Hap → ℝ) : ℝ := p (0, 0) * p (1, 1) / (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0))

/-- Marginal allele frequency at marker 1, `f₁ = p₁₀ + p₁₁`. -/
def freq1 (p : Hap → ℝ) : ℝ := p (1, 0) + p (1, 1)

/-- Marginal allele frequency at marker 2, `f₂ = p₀₁ + p₁₁`. -/
def freq2 (p : Hap → ℝ) : ℝ := p (0, 1) + p (1, 1)

/-- HWE genotype-cell probability `P_g = ∑_{geno h h' = g} p_h p_{h'}`. -/
def cellProb (p : Hap → ℝ) (g : Cell) : ℝ := ∑ h, ∑ h', if geno h h' = g then p h * p h' else 0

/-! ## The five linear invariants (eq. W-invariants, IAA) -/

/-- `W₁ = 2μ₀₁ − μ₀₀ − μ₀₂`. -/
def W1 (μ : Cell → ℝ) : ℝ := 2 * μ (0, 1) - μ (0, 0) - μ (0, 2)

/-- `W₂ = 2μ₁₀ − μ₀₀ − μ₂₀`. -/
def W2 (μ : Cell → ℝ) : ℝ := 2 * μ (1, 0) - μ (0, 0) - μ (2, 0)

/-- `W₃ = 2μ₁₂ − μ₀₂ − μ₂₂`. -/
def W3 (μ : Cell → ℝ) : ℝ := 2 * μ (1, 2) - μ (0, 2) - μ (2, 2)

/-- `W₄ = 2μ₂₁ − μ₂₀ − μ₂₂`. -/
def W4 (μ : Cell → ℝ) : ℝ := 2 * μ (2, 1) - μ (2, 0) - μ (2, 2)

/-- `W₅(θ) = μ₁₁ − (θ/2)(μ₀₀ + μ₂₂) − ((1 − θ)/2)(μ₀₂ + μ₂₀)`. -/
def W5 (θ : ℝ) (μ : Cell → ℝ) : ℝ := μ (1, 1) - θ / 2 * (μ (0, 0) + μ (2, 2)) - (1 - θ) / 2 * (μ (0, 2) + μ (2, 0))

/-- The additive-by-additive corner contrast `I_AA = μ₀₀ + μ₂₂ − μ₀₂ − μ₂₀` (eq. IAA). -/
def IAA (μ : Cell → ℝ) : ℝ := μ (0, 0) + μ (2, 2) - μ (0, 2) - μ (2, 0)

/-- The direct-dominance-immune contrast `W̃₅(θ) = W₅(θ) − ¼(W₁ + W₂ + W₃ + W₄)` (eq. W5-tilde). -/
def W5tilde (θ : ℝ) (μ : Cell → ℝ) : ℝ := W5 θ μ - (W1 μ + W2 μ + W3 μ + W4 μ) / 4

/-- The invariant vector `W(θ) = L(θ) μ = (W₁, W₂, W₃, W₄, W₅(θ)) ∈ ℝ⁵`. -/
def Wvec (θ : ℝ) (μ : Cell → ℝ) : Fin 5 → ℝ := ![W1 μ, W2 μ, W3 μ, W4 μ, W5 θ μ]

/-- `L(θ) : ℝ⁹ → ℝ⁵` as a linear map. -/
def Lmap (θ : ℝ) : (Cell → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun := Wvec θ
  map_add' μ ν := by
    funext i
    fin_cases i <;> simp [Wvec, W1, W2, W3, W4, W5] <;> ring
  map_smul' c μ := by
    funext i
    fin_cases i <;> simp [Wvec, W1, W2, W3, W4, W5] <;> ring

/-- `L(θ)` as a `5 × 9` matrix. -/
noncomputable def Lmat (θ : ℝ) : Matrix (Fin 5) Cell ℝ := LinearMap.toMatrix' (Lmap θ)

/-- `L_add(θ) = {μ ∈ ℝ⁹ : W₁ = W₂ = W₃ = W₄ = W₅(θ) = 0}` (eq. Ladd), the kernel of `L(θ)`. -/
def Ladd (θ : ℝ) : Submodule ℝ (Cell → ℝ) := LinearMap.ker (Lmap θ)

/-! ## The finite chromosome-local model -/

/-- A chromosome-local law with tag marginal `p`: the joint law `ν h ω ≥ 0` of one chromosome's tag haplotype `h` and untagged state `ω ∈ Ω`, with `∑_ω ν h ω = p h`. It
is a probability law if `∑ p h = 1`. -/
structure ChromLaw (Ω : Type*) [Fintype Ω] (p : Hap → ℝ) where
  /-- The joint law of a chromosome's tag haplotype and untagged state. -/
  ν : Hap → Ω → ℝ
  nonneg : ∀ h ω, 0 ≤ ν h ω
  marg : ∀ h, ∑ ω, ν h ω = p h

/-- The tag-only law (no untagged state): `ν h () = p h`. -/
def tagLaw (p : Hap → ℝ) : Hap → Unit → ℝ := fun h _ => p h

variable {Ω : Type*} [Fintype Ω]

/-- Probability, for two i.i.d. chromosomes with law `ν`, that the ordered diplotype `(h, h')` satisfies `E`. -/
def probEv (ν : Hap → Ω → ℝ) (E : Hap → Hap → Prop) [DecidableRel E] : ℝ := ∑ h, ∑ ω, ∑ h', ∑ ω', if E h h' then ν h ω * ν h' ω' else 0

/-- Conditional expectation `E[f | E]` of a function `f` of both chromosomes' full states, for two i.i.d. chromosomes with law `ν`. -/
noncomputable def condExp (ν : Hap → Ω → ℝ) (E : Hap → Hap → Prop) [DecidableRel E] (f : Hap → Ω → Hap → Ω → ℝ) : ℝ :=
  (∑ h, ∑ ω, ∑ h', ∑ ω', if E h h' then ν h ω * ν h' ω' * f h ω h' ω' else 0) / probEv ν E

/-- The cell mean `μ_g = E[Y | G = g]` of a model whose genetic value has conditional mean `y` given both chromosomes' full states. A residual `ε` with `E[ε | G₁, G₂] =
0` (eq. add-arch) does not change cell means, so `μ_g` is the genotype-conditional mean of `y`. -/
noncomputable def cellMean (ν : Hap → Ω → ℝ) (y : Hap → Ω → Hap → Ω → ℝ) (g : Cell) : ℝ := condExp ν (fun h h' => geno h h' = g) y

/-- The cell variance `σ²_g = Var(Y | G = g)` when `E[Y | states] = y` and the residual has conditional variance `σε2 ≥ 0` given the states (so `E[Y² | states] = y² +
σε2`). -/
noncomputable def cellVar (ν : Hap → Ω → ℝ) (y : Hap → Ω → Hap → Ω → ℝ) (σε2 : ℝ) (g : Cell) :
    ℝ := condExp ν (fun h h' => geno h h' = g) (fun h ω h' ω' => y h ω h' ω' ^ 2 + σε2) - cellMean ν y g ^ 2

/-- The conditional variance `Var(Y | E)` when `E[Y | states] = y` and the residual has conditional variance `σε2 ≥ 0` given the states. -/
noncomputable def condVar (ν : Hap → Ω → ℝ) (E : Hap → Hap → Prop) [DecidableRel E] (y : Hap → Ω → Hap → Ω → ℝ) (σε2 : ℝ) : ℝ :=
  condExp ν E (fun h ω h' ω' => y h ω h' ω' ^ 2 + σε2) - condExp ν E y ^ 2

/-! ## Architectures -/

/-- A chromosome-local additive genetic value `E[Y | states] = μ₀ + x(h⁽¹⁾, ω⁽¹⁾) + x(h⁽²⁾, ω⁽²⁾)`. The paper's class `A_add` (eq. add-arch) is `Ω = Fin K → Fin 2`, `x =
untaggedAdd β`; a cis-only model takes `x h ω = c_h`. -/
def addValue (μ0 : ℝ) (x : Hap → Ω → ℝ) : Hap → Ω → Hap → Ω → ℝ := fun h ω h' ω' => μ0 + x h ω + x h' ω'

/-- One chromosome's untagged additive value `∑ₖ βₖ U_k` (eq. add-arch). -/
def untaggedAdd {K : ℕ} (β : Fin K → ℝ) : Hap → (Fin K → Fin 2) → ℝ := fun _ ω => ∑ k, β k * ((ω k).val : ℝ)

/-- Independent Bernoulli untagged alleles: `U_k | h ~ Bernoulli(q k h)`, independently over `k`, on a chromosome with tag haplotype frequency `p h`, for `q k h ∈ [0,
1]`. -/
def bernoulliLaw {K : ℕ} (p : Hap → ℝ) (q : Fin K → Hap → ℝ) : Hap → (Fin K → Fin 2) → ℝ := fun h ω => p h * ∏ k, (if ω k = 1 then q k h else 1 - q k h)

/-- `q_{k,h} = P(U_k = 1 | h)` under a chromosome law `ν` with tag marginal `p`. -/
noncomputable def condFreq {K : ℕ} (ν : Hap → (Fin K → Fin 2) → ℝ) (p : Hap → ℝ) (k : Fin K) (h : Hap) : ℝ := (∑ ω, if ω k = 1 then ν h ω else 0) / p h

/-- The dominance architecture (eq. dom-arch): `E[Y | states] = μ₀ + ∑ₖ [aₖ (U⁽¹⁾ₖ + U⁽²⁾ₖ) + dₖ 1{U⁽¹⁾ₖ + U⁽²⁾ₖ = 1}]`. -/
def domValue {K : ℕ} (μ0 : ℝ) (a d : Fin K → ℝ) :
    Hap → (Fin K → Fin 2) → Hap → (Fin K → Fin 2) → ℝ := fun _ ω _ ω' => μ0 + ∑ k, (a k * (((ω k).val : ℝ) + (ω' k).val) +
    d k * (if (ω k).val + (ω' k).val = 1 then 1 else 0))

/-- The `K = 2` rhombus of Theorem 4(3): `q₁ = (0, ½, ½, 1)`, `q₂ = (½, 0, 1, ½)`. -/
def rhombusQ : Fin 2 → Hap → ℝ := ![hapVec 0 (1 / 2) (1 / 2) 1, hapVec (1 / 2) 0 1 (1 / 2)]

/-- The `K = 3` construction of Theorem 4(3): the rhombus plus `q₃ = (0, 0, 0, 1)`. -/
def k3Q : Fin 3 → Hap → ℝ := ![hapVec 0 (1 / 2) (1 / 2) 1, hapVec (1 / 2) 0 1 (1 / 2), hapVec 0 0 0 1]

/-- The `K = 4` construction of Theorem 4(3): the four deterministic alleles `U_h = 1{h⁽ᵐ⁾ = h}`, in the order `00, 01, 10, 11`. -/
def k4Q : Fin 4 → Hap → ℝ := ![hapVec 1 0 0 0, hapVec 0 1 0 0, hapVec 0 0 1 0, hapVec 0 0 0 1]

/-- The saturated nine-genotype parameterization (eq. saturated). -/
def saturated (μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD : ℝ) (g : Cell) : ℝ :=
  let g1 : ℝ := g.1.val
  let g2 : ℝ := g.2.val
  let i1 : ℝ := if g.1 = 1 then 1 else 0
  let i2 : ℝ := if g.2 = 1 then 1 else 0
  μ0 + α1 * g1 + α2 * g2 + δ1 * i1 + δ2 * i2 + βAA * g1 * g2 + βAD * g1 * i2 + βDA * i1 * g2 +
    βDD * i1 * i2

/-! ## Phase classes of double heterozygotes -/

/-- The ordered diplotype `(h, h')` is a cis (coupling) double heterozygote, `{h, h'} = {00, 11}`. -/
def IsCis (h h' : Hap) : Prop := (h = (0, 0) ∧ h' = (1, 1)) ∨ (h = (1, 1) ∧ h' = (0, 0))

/-- The ordered diplotype `(h, h')` is a trans (repulsion) double heterozygote, `{h, h'} = {01, 10}`. -/
def IsTrans (h h' : Hap) : Prop := (h = (0, 1) ∧ h' = (1, 0)) ∨ (h = (1, 0) ∧ h' = (0, 1))

instance : DecidableRel IsCis := fun h h' => by unfold IsCis; infer_instance

instance : DecidableRel IsTrans := fun h h' => by unfold IsTrans; infer_instance

variable {Ω : Type*} [Fintype Ω]

/-- The double-heterozygote variance contrast `Δ_Var(1,1) = σ²₁₁ − σ̄²_{θ-corner}` (eq. dvar). -/
def dVar (θ : ℝ) (σ2 : Cell → ℝ) : ℝ := σ2 (1, 1) - (θ / 2 * (σ2 (0, 0) + σ2 (2, 2)) + (1 - θ) / 2 * (σ2 (0, 2) + σ2 (2, 0)))

/-- The phased double-heterozygote contrast `Δ_ph = E[Y | Z = cis] − E[Y | Z = trans]`. -/
def phaseContrast (ν : Hap → Ω → ℝ) (y : Hap → Ω → Hap → Ω → ℝ) : ℝ := condExp ν IsCis y - condExp ν IsTrans y

/-- `P(Ẑ = zhat | Z = z)` under symmetric switch error `psw` (`true` = cis). -/
def switchKernel (psw : ℝ) (z zhat : Bool) : ℝ := if z = zhat then 1 - psw else psw

/-- `E[Y | Ẑ = zhat]` among double heterozygotes, when the called phase `Ẑ` depends on the states only through the true phase `Z` (genotype-only phasing), with symmetric
switch error `psw`, and is independent of the residual given the states. -/
def calledMean (ν : Hap → Ω → ℝ) (y : Hap → Ω → Hap → Ω → ℝ) (psw : ℝ) (zhat : Bool) : ℝ := (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = (1, 1) then
      ν h ω * ν h' ω' * switchKernel psw (decide (IsCis h h')) zhat * y h ω h' ω' else 0) / (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = (1, 1) then
      ν h ω * ν h' ω' * switchKernel psw (decide (IsCis h h')) zhat else 0)

/-! ## Homogeneous Wright inbreeding and HWE-EM -/

variable [DecidableEq Ω]

/-- The joint weight of the two chromosomes' full states under homogeneous Wright inbreeding with parameter `F ∈ [0, 1)`: `(1 − F) ν(h,ω) ν(h',ω') + F ν(h,ω) 1{(h,ω) =
(h',ω')}`. -/
def inbredWeight (F : ℝ) (ν : Hap → Ω → ℝ) (h : Hap) (ω : Ω) (h' : Hap) (ω' : Ω) : ℝ := (1 - F) * (ν h ω * ν h' ω') + if h = h' ∧ ω = ω' then F * ν h ω else 0

/-- Cell means `E[Y | G = g]` under homogeneous Wright inbreeding with parameter `F`. -/
def inbredCellMean (F : ℝ) (ν : Hap → Ω → ℝ) (y : Hap → Ω → Hap → Ω → ℝ) (g : Cell) : ℝ :=
  (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = g then inbredWeight F ν h ω h' ω' * y h ω h' ω' else 0) /
    (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = g then inbredWeight F ν h ω h' ω' else 0)

/-- Cell variances `Var(Y | G = g)` under homogeneous Wright inbreeding with parameter `F`, when the residual has conditional variance `σε2 ≥ 0` given the states. -/
def inbredCellVar (F : ℝ) (ν : Hap → Ω → ℝ) (y : Hap → Ω → Hap → Ω → ℝ) (σε2 : ℝ) (g : Cell) : ℝ := (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = g then
      inbredWeight F ν h ω h' ω' * (y h ω h' ω' ^ 2 + σε2) else 0) / (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = g then inbredWeight F ν h ω h' ω' else 0) -
    inbredCellMean F ν y g ^ 2

/-- Genotype-cell probabilities under homogeneous Wright inbreeding: `P_g = ∑_{geno h h' = g} ((1 − F) p_h p_{h'} + F p_h 1{h = h'})`, for `max_h(−p_h/(1 − p_h)) ≤ F <
1`. -/
def inbredCellProb (F : ℝ) (p : Hap → ℝ) (g : Cell) : ℝ := ∑ h, ∑ h', if geno h h' = g then (1 - F) * (p h * p h') + (if h = h' then F * p h else 0) else 0

/-- One population HWE-EM step: the new frequency of `h` is half the expected number of copies of `h` per individual, given genotype-cell probabilities `P` and cis-phase
probability `θ` for double heterozygotes (eq. em-fixed for `h = 00`). -/
def emStep (P : Cell → ℝ) (θ : ℝ) (h : Hap) : ℝ := if h = (0, 0) then (2 * P (0, 0) + P (0, 1) + P (1, 0) + P (1, 1) * θ) / 2
  else if h = (0, 1) then (2 * P (0, 2) + P (0, 1) + P (1, 2) + P (1, 1) * (1 - θ)) / 2
  else if h = (1, 0) then (2 * P (2, 0) + P (1, 0) + P (2, 1) + P (1, 1) * (1 - θ)) / 2 else (2 * P (2, 2) + P (1, 2) + P (2, 1) + P (1, 1) * θ) / 2

/-! ## Mixtures of panmictic subpopulations (Wahlund) -/

variable {S : Type*} [Fintype S]

/-- Pooled cell mean of a mixture with weights `π`, subpopulation haplotype laws `ps s` (HWE inside each) and baseline means `m0 s` (zero genetic effect inside each
subpopulation). -/
def mixCellMean (π : S → ℝ) (ps : S → Hap → ℝ) (m0 : S → ℝ) (g : Cell) : ℝ := (∑ s, π s * cellProb (ps s) g * m0 s) / ∑ s, π s * cellProb (ps s) g

/-- Posterior subpopulation weights `π(s | g) = π_s P_g^(s) / ∑_{s'} π_{s'} P_g^(s')`. -/
def mixPost (π : S → ℝ) (ps : S → Hap → ℝ) (g : Cell) (s : S) : ℝ := π s * cellProb (ps s) g / ∑ s', π s' * cellProb (ps s') g

/-- Total variation distance `TV(ν, π) = ½ ∑ₛ |νₛ − πₛ|`. -/
def tvDist (ν π : S → ℝ) : ℝ := (1 / 2) * ∑ s, |ν s - π s|

/-- The right side of eq. (W-dom). For `θ = θ(p)` it is the invariant vector `(W₁, W₂, W₃, W₄, W₅(θ))` of `K` dominant untagged variants with conditional allele
frequencies `q k h` and dominance deviations `d k` (Theorem 4(1)). -/
def domW (θ : ℝ) {K : ℕ} (q : Fin K → Hap → ℝ) (d : Fin K → ℝ) : Fin 5 → ℝ := ![2 * ∑ k, d k * (q k (0, 0) - q k (0, 1)) ^ 2,
    2 * ∑ k, d k * (q k (0, 0) - q k (1, 0)) ^ 2, 2 * ∑ k, d k * (q k (0, 1) - q k (1, 1)) ^ 2, 2 * ∑ k, d k * (q k (1, 0) - q k (1, 1)) ^ 2,
    ∑ k, d k * (θ * (q k (0, 0) - q k (1, 1)) ^ 2 + (1 - θ) * (q k (0, 1) - q k (1, 0)) ^ 2)]

/-- `+K_quad(θ)`: the vectors `domW θ q d` of finitely many dominant untagged variants with `q k h ∈ [0,1]` and every `d k ≥ 0`. -/
def KquadPlus (θ : ℝ) : Set (Fin 5 → ℝ) := {w | ∃ (K : ℕ) (q : Fin K → Hap → ℝ) (d : Fin K → ℝ), (∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) ∧ (∀ k, 0 ≤ d k) ∧ w = domW θ q d}

/-- `K_quad(θ) = +K_quad(θ) ∪ −K_quad(θ)`. -/
def Kquad (θ : ℝ) : Set (Fin 5 → ℝ) := KquadPlus θ ∪ {w | -w ∈ KquadPlus θ}

/-- The Gram matrix of eq. (gram), written with the squared lengths `e1sq = e₁²`, …, `l1sq = ℓ₁²`, `l2sq = ℓ₂²`. -/
def gramMat (e1sq e2sq e3sq e4sq l1sq l2sq : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • !![2 * e1sq, e1sq + e2sq - l2sq, e1sq + l1sq - e3sq;
                   e1sq + e2sq - l2sq, 2 * e2sq, e2sq + l1sq - e4sq; e1sq + l1sq - e3sq, e2sq + l1sq - e4sq, 2 * l1sq]

/-- The equal-MAF symmetric slice `p₀₀ = p₁₁ = (1 + r)/4`, `p₀₁ = p₁₀ = (1 − r)/4`. -/
def symP (r : ℝ) : Hap → ℝ := fun h => if h = (0, 0) ∨ h = (1, 1) then (1 + r) / 4 else (1 - r) / 4

/-- `Σ_W(p) = L(θ) diag(P_g⁻¹) L(θ)ᵀ` with `θ = θ(p)` and HWE cell probabilities `P_g`. -/
def SigmaW (p : Hap → ℝ) : Matrix (Fin 5) (Fin 5) ℝ := Lmat (theta p) * diagonal (fun g => (cellProb p g)⁻¹) * (Lmat (theta p))ᵀ

/-- The invariant vector of pure diploid `G₁G₂` epistasis with `β_AA = 1`: `v = (0, 0, 0, 0, 1 − 2θ)`. -/
def vEpi (θ : ℝ) : Fin 5 → ℝ := ![0, 0, 0, 0, 1 - 2 * θ]

/-- `S_quad(p) = min_{w ∈ K_quad(θ)} (v − w)ᵀ Σ_W(p)⁻¹ (v − w)` (as an infimum). -/
def Squad (p : Hap → ℝ) : ℝ := sInf ((fun w => (vEpi (theta p) - w) ⬝ᵥ ((SigmaW p)⁻¹ *ᵥ (vEpi (theta p) - w))) '' Kquad (theta p))

/-- `N V_pheno(θ) / σ²` for homoscedastic noise `σ²` and cell counts `n_g = N P_g` (eq. var-decomp): `1/P₁₁ + (θ²/4)(1/P₀₀ + 1/P₂₂) + ((1−θ)²/4)(1/P₀₂ + 1/P₂₀)`. -/
def VphenoN (p : Hap → ℝ) : ℝ := 1 / cellProb p (1, 1) + theta p ^ 2 / 4 * (1 / cellProb p (0, 0) + 1 / cellProb p (2, 2)) +
    (1 - theta p) ^ 2 / 4 * (1 / cellProb p (0, 2) + 1 / cellProb p (2, 0))

/-- `S_{W₅}(p) = (1 − 2θ)² / [N V_pheno(θ)/σ²]`. -/
def SW5 (p : Hap → ℝ) : ℝ := (1 - 2 * theta p) ^ 2 / VphenoN p

variable {Ω : Type*} [MeasurableSpace Ω] {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- `X` and `X'` are the two chromosomes of an individual, each with its tag haplotype and its untagged state. They are independent, and each has the chromosome law `ν`.
This is two-locus Hardy–Weinberg equilibrium with chromosome-local untagged alleles. -/
structure TwoChromosomes (P : Measure Ω₀) (ν : Hap → Ω → ℝ) (X X' : Ω₀ → Hap × Ω) : Prop where
  measurable_fst : Measurable X
  measurable_snd : Measurable X'
  indep : IndepFun X X' P
  law_fst : ∀ h ω, P.real {o | X o = (h, ω)} = ν h ω
  law_snd : ∀ h ω, P.real {o | X' o = (h, ω)} = ν h ω

/-- The genotype cell `(G₁, G₂)` of an individual with chromosomes `X` and `X'`. -/
def genoOf (X X' : Ω₀ → Hap × Ω) (o : Ω₀) : Cell := geno (X o).1 (X' o).1

/-- The residual `ε = Y - y`, where `y` is the genetic value as a function of both chromosomes' full states. -/
def residual (y : Hap → Ω → Hap → Ω → ℝ) (X X' : Ω₀ → Hap × Ω) (Y : Ω₀ → ℝ) (o : Ω₀) : ℝ := Y o - y (X o).1 (X o).2 (X' o).1 (X' o).2

/-- The information in the genotype `(G₁, G₂)`. -/
abbrev genoInfo (X X' : Ω₀ → Hap × Ω) : MeasurableSpace Ω₀ := MeasurableSpace.comap (genoOf X X') ⊤

/-- The information in both chromosomes' tag haplotypes and untagged states. -/
abbrev stateInfo (X X' : Ω₀ → Hap × Ω) : MeasurableSpace Ω₀ := MeasurableSpace.comap (fun o => (X o, X' o)) ⊤

/-- One observed individual: the genotype cell `(G₁, G₂)` and the trait value `Y`. -/
abbrev Obs := Cell × ℝ

/-- The genotype of an individual with law `Q` has the Hardy–Weinberg cell probabilities `P_g` of the haplotype frequencies `p`. -/
def HasGenotypeLaw (Q : Measure Obs) (p : Hap → ℝ) : Prop := ∀ g, Q.real {o | o.1 = g} = cellProb p g

/-! ## Population moments in a cell -/

/-- The conditional law of the trait in genotype cell `g`, for an individual with law `Q`. -/
def cellLaw (Q : Measure Obs) (g : Cell) : Measure ℝ := (Q[|{o | o.1 = g}]).map Prod.snd

/-- The cell mean `μ_g = E[Y | G = g]`. -/
def popMean (Q : Measure Obs) (g : Cell) : ℝ := ∫ v, v ∂(cellLaw Q g)

/-- The cell variance `σ²_g = Var(Y | G = g)`. -/
def popVar (Q : Measure Obs) (g : Cell) : ℝ := Var[fun v => v; cellLaw Q g]

/-- The fourth-moment excess `E[(Y - μ_g)⁴ | G = g] - 3 σ_g⁴` in cell `g`. It is `0` for a normal law. -/
def popExcess (Q : Measure Obs) (g : Cell) : ℝ := ∫ v, (v - popMean Q g) ^ 4 ∂(cellLaw Q g) - 3 * popVar Q g ^ 2

/-! ## The sample and its statistics -/

/-- The law of a sample of `N` independent individuals with law `Q`. -/
def sampleLaw (Q : Measure Obs) (N : ℕ) : Measure (Fin N → Obs) := Measure.pi fun _ => Q

variable {N : ℕ}

/-- The number `n_g` of individuals in genotype cell `g`. -/
def count (s : Fin N → Obs) (g : Cell) : ℕ := #{i | (s i).1 = g}

/-- The sample mean of the trait in cell `g`. -/
def sampleMean (s : Fin N → Obs) (g : Cell) : ℝ := (∑ i with (s i).1 = g, (s i).2) / count s g

/-- The sample variance `s²_g` of the trait in cell `g`, with divisor `n_g - 1`. -/
def sampleVar (s : Fin N → Obs) (g : Cell) : ℝ := (∑ i with (s i).1 = g, ((s i).2 - sampleMean s g) ^ 2) / ((count s g : ℝ) - 1)

/-- The event that no genotype cell is empty. -/
def filled (N : ℕ) : Set (Fin N → Obs) := {s | ∀ g, 1 ≤ count s g}

/-- The event that the genotype counts are `n`. -/
def countsAre (N : ℕ) (n : Cell → ℕ) : Set (Fin N → Obs) := {s | count s = n}

/-- The phenotype-noise part `V_pheno(θ)` of the variance of the estimated `W₅` (eq. var-decomp), for cell variances `σ2` and cell counts `n`. -/
def Vpheno (σ2 : Cell → ℝ) (θ : ℝ) (n : Cell → ℝ) : ℝ :=
  σ2 (1, 1) / n (1, 1) + θ ^ 2 / 4 * (σ2 (0, 0) / n (0, 0) + σ2 (2, 2) / n (2, 2)) + (1 - θ) ^ 2 / 4 * (σ2 (0, 2) / n (0, 2) + σ2 (2, 0) / n (2, 0))

/-! ## The unphased haplotype estimator -/

/-- The likelihood of haplotype frequencies `p` for unphased genotype counts `n` under two-locus Hardy–Weinberg equilibrium, without the multinomial coefficient, which
does not depend on `p`. -/
def likelihood (n : Cell → ℕ) (p : Hap → ℝ) : ℝ := ∏ g, cellProb p g ^ n g

/-- `p` maximizes the likelihood of the unphased genotype counts `n` over all haplotype distributions. -/
def IsMaxLikelihood (n : Cell → ℕ) (p : Hap → ℝ) : Prop := Simplex p ∧ ∀ p', Simplex p' → likelihood n p' ≤ likelihood n p

/-- Haplotype frequencies in the three free coordinates `η = (p₀₀, p₀₁, p₁₀)`, with `p₁₁ = 1 - p₀₀ - p₀₁ - p₁₀`. -/
def fromCoords (η : Fin 3 → ℝ) : Hap → ℝ := hapVec (η 0) (η 1) (η 2) (1 - η 0 - η 1 - η 2)

/-- The three free coordinates `(p₀₀, p₀₁, p₁₀)` of haplotype frequencies `p`. -/
def coords (p : Hap → ℝ) : Fin 3 → ℝ := ![p (0, 0), p (0, 1), p (1, 0)]

/-- The gradient at `p` of a function of the haplotype frequencies, in the three free coordinates, for `∑ p h = 1` and a function with these partial derivatives. -/
def gradient (f : (Hap → ℝ) → ℝ) (p : Hap → ℝ) (a : Fin 3) : ℝ := deriv (fun x => f (fromCoords (Function.update (coords p) a x))) (coords p a)

/-- The `3 × 3` Fisher information matrix of the unphased genotype of one individual: the mean of the products of the partial derivatives of `log P_g`. -/
def fisherInfo (p : Hap → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => ∑ g, cellProb p g * (gradient (fun r => Real.log (cellProb r g)) p a * gradient (fun r => Real.log (cellProb r g)) p b)

/-! ## The double-heterozygote variance channel -/

/-- The pooled sample variance of the eight cells other than `(1, 1)`, if none of them is empty and one has at least two individuals. -/
def pooledVar (s : Fin N → Obs) : ℝ := (∑ g with g ≠ (1, 1), ((count s g : ℝ) - 1) * sampleVar s g) / ∑ g with g ≠ (1, 1), ((count s g : ℝ) - 1)

end PhantomEpistasis
