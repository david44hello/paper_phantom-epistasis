-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Definitions: the two-locus diploid model and the five linear invariants

* `Hap = Fin 2 × Fin 2` are the four tag haplotypes `00, 01, 10, 11`; `Cell = Fin 3 × Fin 3` are
  the nine genotype cells `(g₁, g₂)`; `geno h h'` is the genotype of the ordered diplotype `(h, h')`.
* `W1`–`W4`, `W5 θ`, `IAA` are the five linear invariants and the corner contrast (paper §2.1);
  `Lmap θ` is `L(θ) : ℝ⁹ → ℝ⁵`, `Ladd θ` its kernel `L_add(θ)`.
* The finite chromosome-local model: one chromosome carries a tag haplotype `h` and an untagged
  state `ω ∈ Ω` (a finite type) with joint law `ν h ω`; the two chromosomes of an individual are
  i.i.d. (two-locus HWE and chromosome locality). `y h ω h' ω'` is `E[Y | both chromosomes' full
  states]`; the residual has conditional mean `0` and conditional variance `σε²`. Cell means and
  variances are the conditional moments given the genotype cell, computed as finite sums.
-/

@[expose] public noncomputable section

namespace PhantomEpistasis

open Finset

/-! ## Haplotypes, genotypes, haplotype frequencies -/

/-- A two-locus tag haplotype `h = (b₁, b₂) ∈ {0,1}²`; the paper's `00, 01, 10, 11` are
`(0,0), (0,1), (1,0), (1,1)`. -/
abbrev Hap := Fin 2 × Fin 2

/-- A diploid genotype cell `(g₁, g₂) ∈ {0,1,2}²` (allele counts at the two tag markers). -/
abbrev Cell := Fin 3 × Fin 3

/-- The genotype `(G₁, G₂) = (b₁⁽¹⁾ + b₁⁽²⁾, b₂⁽¹⁾ + b₂⁽²⁾)` of the ordered diplotype `(h, h')`. -/
def geno (h h' : Hap) : Cell :=
  (⟨h.1.val + h'.1.val, by have := h.1.isLt; have := h'.1.isLt; omega⟩,
   ⟨h.2.val + h'.2.val, by have := h.2.isLt; have := h'.2.isLt; omega⟩)

/-- The function on haplotypes with values `a, b, c, e` at `00, 01, 10, 11` (the paper's vector
notation `(q₀₀, q₀₁, q₁₀, q₁₁)`). -/
def hapVec (a b c e : ℝ) : Hap → ℝ := fun h =>
  if h = (0, 0) then a else if h = (0, 1) then b else if h = (1, 0) then c else e

/-- Haplotype copy count `n_k = 1{h = k} + 1{h' = k}` of the ordered diplotype `(h, h')`. -/
def copyCount (h h' k : Hap) : ℕ := (if h = k then 1 else 0) + (if h' = k then 1 else 0)

/-- Haplotype frequencies in the interior of the simplex `Δ₃`: `p_h > 0`, `∑ p_h = 1`. -/
def InteriorSimplex (p : Hap → ℝ) : Prop := (∀ h, 0 < p h) ∧ ∑ h, p h = 1

/-- Haplotype frequencies in the closed simplex `Δ₃`. -/
def Simplex (p : Hap → ℝ) : Prop := (∀ h, 0 ≤ p h) ∧ ∑ h, p h = 1

/-- Linkage disequilibrium `D = p₀₀ p₁₁ − p₀₁ p₁₀`. -/
def LD (p : Hap → ℝ) : ℝ := p (0, 0) * p (1, 1) - p (0, 1) * p (1, 0)

/-- The double-heterozygote cis-phase probability `θ = p₀₀p₁₁ / (p₀₀p₁₁ + p₀₁p₁₀)` (eq. theta). -/
noncomputable def theta (p : Hap → ℝ) : ℝ :=
  p (0, 0) * p (1, 1) / (p (0, 0) * p (1, 1) + p (0, 1) * p (1, 0))

/-- Marginal allele frequency at marker 1, `f₁ = p₁₀ + p₁₁`. -/
def freq1 (p : Hap → ℝ) : ℝ := p (1, 0) + p (1, 1)

/-- Marginal allele frequency at marker 2, `f₂ = p₀₁ + p₁₁`. -/
def freq2 (p : Hap → ℝ) : ℝ := p (0, 1) + p (1, 1)

/-- HWE genotype-cell probability `P_g = ∑_{geno h h' = g} p_h p_{h'}`. -/
def cellProb (p : Hap → ℝ) (g : Cell) : ℝ :=
  ∑ h, ∑ h', if geno h h' = g then p h * p h' else 0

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
def W5 (θ : ℝ) (μ : Cell → ℝ) : ℝ :=
  μ (1, 1) - θ / 2 * (μ (0, 0) + μ (2, 2)) - (1 - θ) / 2 * (μ (0, 2) + μ (2, 0))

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

/-- A chromosome-local law with tag marginal `p`: the joint law `ν h ω ≥ 0` of one chromosome's
tag haplotype `h` and untagged state `ω ∈ Ω`, with `∑_ω ν h ω = p h`. -/
structure ChromLaw (Ω : Type*) [Fintype Ω] (p : Hap → ℝ) where
  /-- The joint law of a chromosome's tag haplotype and untagged state. -/
  ν : Hap → Ω → ℝ
  nonneg : ∀ h ω, 0 ≤ ν h ω
  marg : ∀ h, ∑ ω, ν h ω = p h

/-- The tag-only law (no untagged state): `ν h () = p h`. -/
def tagLaw (p : Hap → ℝ) : Hap → Unit → ℝ := fun h _ => p h

variable {Ω : Type*} [Fintype Ω]

/-- Probability, for two i.i.d. chromosomes with law `ν`, that the ordered diplotype `(h, h')`
satisfies `E`. -/
def probEv (ν : Hap → Ω → ℝ) (E : Hap → Hap → Prop) [DecidableRel E] : ℝ :=
  ∑ h, ∑ ω, ∑ h', ∑ ω', if E h h' then ν h ω * ν h' ω' else 0

/-- Conditional expectation `E[f | E]` of a function `f` of both chromosomes' full states, for two
i.i.d. chromosomes with law `ν`. -/
noncomputable def condExp (ν : Hap → Ω → ℝ) (E : Hap → Hap → Prop) [DecidableRel E]
    (f : Hap → Ω → Hap → Ω → ℝ) : ℝ :=
  (∑ h, ∑ ω, ∑ h', ∑ ω', if E h h' then ν h ω * ν h' ω' * f h ω h' ω' else 0) / probEv ν E

/-- The cell mean `μ_g = E[Y | G = g]` of a model whose genetic value has conditional mean `y`
given both chromosomes' full states. A residual `ε` with `E[ε | G₁, G₂] = 0` (eq. add-arch) does not
change cell means, so `μ_g` is the genotype-conditional mean of `y`. -/
noncomputable def cellMean (ν : Hap → Ω → ℝ) (y : Hap → Ω → Hap → Ω → ℝ) (g : Cell) : ℝ :=
  condExp ν (fun h h' => geno h h' = g) y

/-- The cell variance `σ²_g = Var(Y | G = g)` when `E[Y | states] = y` and the residual has
conditional variance `σε2` given the states (so `E[Y² | states] = y² + σε2`). -/
noncomputable def cellVar (ν : Hap → Ω → ℝ) (y : Hap → Ω → Hap → Ω → ℝ) (σε2 : ℝ) (g : Cell) :
    ℝ :=
  condExp ν (fun h h' => geno h h' = g) (fun h ω h' ω' => y h ω h' ω' ^ 2 + σε2) -
    cellMean ν y g ^ 2

/-- The conditional variance `Var(Y | E)` when `E[Y | states] = y` and the residual has conditional
variance `σε2` given the states. -/
noncomputable def condVar (ν : Hap → Ω → ℝ) (E : Hap → Hap → Prop) [DecidableRel E]
    (y : Hap → Ω → Hap → Ω → ℝ) (σε2 : ℝ) : ℝ :=
  condExp ν E (fun h ω h' ω' => y h ω h' ω' ^ 2 + σε2) - condExp ν E y ^ 2

/-! ## Architectures -/

/-- A chromosome-local additive genetic value `E[Y | states] = μ₀ + x(h⁽¹⁾, ω⁽¹⁾) + x(h⁽²⁾, ω⁽²⁾)`.
The paper's class `A_add` (eq. add-arch) is `Ω = Fin K → Fin 2`, `x = untaggedAdd β`; a cis-only
model takes `x h ω = c_h`. -/
def addValue (μ0 : ℝ) (x : Hap → Ω → ℝ) : Hap → Ω → Hap → Ω → ℝ :=
  fun h ω h' ω' => μ0 + x h ω + x h' ω'

/-- One chromosome's untagged additive value `∑ₖ βₖ U_k` (eq. add-arch). -/
def untaggedAdd {K : ℕ} (β : Fin K → ℝ) : Hap → (Fin K → Fin 2) → ℝ :=
  fun _ ω => ∑ k, β k * ((ω k).val : ℝ)

/-- Independent Bernoulli untagged alleles: `U_k | h ~ Bernoulli(q k h)`, independently over `k`,
on a chromosome with tag haplotype frequency `p h`. -/
def bernoulliLaw {K : ℕ} (p : Hap → ℝ) (q : Fin K → Hap → ℝ) : Hap → (Fin K → Fin 2) → ℝ :=
  fun h ω => p h * ∏ k, (if ω k = 1 then q k h else 1 - q k h)

/-- `q_{k,h} = P(U_k = 1 | h)` under a chromosome law `ν` with tag marginal `p`. -/
noncomputable def condFreq {K : ℕ} (ν : Hap → (Fin K → Fin 2) → ℝ) (p : Hap → ℝ) (k : Fin K)
    (h : Hap) : ℝ :=
  (∑ ω, if ω k = 1 then ν h ω else 0) / p h

/-- The dominance architecture (eq. dom-arch):
`E[Y | states] = μ₀ + ∑ₖ [aₖ (U⁽¹⁾ₖ + U⁽²⁾ₖ) + dₖ 1{U⁽¹⁾ₖ + U⁽²⁾ₖ = 1}]`. -/
def domValue {K : ℕ} (μ0 : ℝ) (a d : Fin K → ℝ) :
    Hap → (Fin K → Fin 2) → Hap → (Fin K → Fin 2) → ℝ :=
  fun _ ω _ ω' => μ0 + ∑ k, (a k * (((ω k).val : ℝ) + (ω' k).val) +
    d k * (if (ω k).val + (ω' k).val = 1 then 1 else 0))

/-- The `K = 2` rhombus of Theorem 4(3): `q₁ = (0, ½, ½, 1)`, `q₂ = (½, 0, 1, ½)`. -/
def rhombusQ : Fin 2 → Hap → ℝ := ![hapVec 0 (1 / 2) (1 / 2) 1, hapVec (1 / 2) 0 1 (1 / 2)]

/-- The `K = 3` construction of Theorem 4(3): the rhombus plus `q₃ = (0, 0, 0, 1)`. -/
def k3Q : Fin 3 → Hap → ℝ :=
  ![hapVec 0 (1 / 2) (1 / 2) 1, hapVec (1 / 2) 0 1 (1 / 2), hapVec 0 0 0 1]

/-- The saturated nine-genotype parameterization (eq. saturated). -/
def saturated (μ0 α1 α2 δ1 δ2 βAA βAD βDA βDD : ℝ) (g : Cell) : ℝ :=
  let g1 : ℝ := g.1.val
  let g2 : ℝ := g.2.val
  let i1 : ℝ := if g.1 = 1 then 1 else 0
  let i2 : ℝ := if g.2 = 1 then 1 else 0
  μ0 + α1 * g1 + α2 * g2 + δ1 * i1 + δ2 * i2 + βAA * g1 * g2 + βAD * g1 * i2 + βDA * i1 * g2 +
    βDD * i1 * i2

end PhantomEpistasis
