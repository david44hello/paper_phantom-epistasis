-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs.Model
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Definitions: the dominance cone `K_quad(θ)` and the local-alternative non-centralities

* `domW θ q d` is the invariant vector of `K` untagged dominant variants with conditional allele
  frequencies `q k h` and dominance deviations `d k` (the right side of eq. W-dom).
* `KquadPlus θ` is the set of such vectors with `q k h ∈ [0,1]` and every `d k ≥ 0`; `Kquad θ` is
  `KquadPlus θ ∪ −KquadPlus θ` (paper, Theorem 4(2)).
* `SigmaW p = L(θ) diag(P_g⁻¹) L(θ)ᵀ`, `vEpi θ = (0,0,0,0,1−2θ)`, and `Squad p` is
  `min_{w ∈ K_quad(θ)} (v − w)ᵀ Σ_W⁻¹ (v − w)` (paper, Theorem 5B).
* `VphenoN p = N V_pheno(θ)/σ²` for homoscedastic noise and cell counts `n_g = N P_g`, and
  `SW5 p = (1 − 2θ)² / VphenoN p` (paper, Theorem 5B).
-/

@[expose] public noncomputable section

namespace PhantomEpistasis

open Finset Matrix

/-- The invariant vector `(W₁, W₂, W₃, W₄, W₅(θ))` of `K` dominant untagged variants with
conditional allele frequencies `q k h` and dominance deviations `d k` (right side of eq. W-dom). -/
def domW (θ : ℝ) {K : ℕ} (q : Fin K → Hap → ℝ) (d : Fin K → ℝ) : Fin 5 → ℝ :=
  ![2 * ∑ k, d k * (q k (0, 0) - q k (0, 1)) ^ 2,
    2 * ∑ k, d k * (q k (0, 0) - q k (1, 0)) ^ 2,
    2 * ∑ k, d k * (q k (0, 1) - q k (1, 1)) ^ 2,
    2 * ∑ k, d k * (q k (1, 0) - q k (1, 1)) ^ 2,
    ∑ k, d k * (θ * (q k (0, 0) - q k (1, 1)) ^ 2 + (1 - θ) * (q k (0, 1) - q k (1, 0)) ^ 2)]

/-- `+K_quad(θ)`: invariant vectors of finitely many dominant untagged variants with `q k h ∈ [0,1]`
and every `d k ≥ 0`. -/
def KquadPlus (θ : ℝ) : Set (Fin 5 → ℝ) :=
  {w | ∃ (K : ℕ) (q : Fin K → Hap → ℝ) (d : Fin K → ℝ),
    (∀ k h, 0 ≤ q k h ∧ q k h ≤ 1) ∧ (∀ k, 0 ≤ d k) ∧ w = domW θ q d}

/-- `K_quad(θ) = +K_quad(θ) ∪ −K_quad(θ)`. -/
def Kquad (θ : ℝ) : Set (Fin 5 → ℝ) := KquadPlus θ ∪ {w | -w ∈ KquadPlus θ}

/-- The Gram matrix of eq. (gram), written with the squared lengths `e1sq = e₁²`, …, `l1sq = ℓ₁²`,
`l2sq = ℓ₂²`. -/
def gramMat (e1sq e2sq e3sq e4sq l1sq l2sq : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • !![2 * e1sq, e1sq + e2sq - l2sq, e1sq + l1sq - e3sq;
                   e1sq + e2sq - l2sq, 2 * e2sq, e2sq + l1sq - e4sq;
                   e1sq + l1sq - e3sq, e2sq + l1sq - e4sq, 2 * l1sq]

/-- The equal-MAF symmetric slice `p₀₀ = p₁₁ = (1 + r)/4`, `p₀₁ = p₁₀ = (1 − r)/4`. -/
def symP (r : ℝ) : Hap → ℝ := fun h => if h = (0, 0) ∨ h = (1, 1) then (1 + r) / 4 else (1 - r) / 4

/-- `Σ_W(p) = L(θ) diag(P_g⁻¹) L(θ)ᵀ` with `θ = θ(p)` and HWE cell probabilities `P_g`. -/
def SigmaW (p : Hap → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Lmat (theta p) * diagonal (fun g => (cellProb p g)⁻¹) * (Lmat (theta p))ᵀ

/-- The invariant vector of pure diploid `G₁G₂` epistasis with `β_AA = 1`:
`v = (0, 0, 0, 0, 1 − 2θ)`. -/
def vEpi (θ : ℝ) : Fin 5 → ℝ := ![0, 0, 0, 0, 1 - 2 * θ]

/-- `S_quad(p) = min_{w ∈ K_quad(θ)} (v − w)ᵀ Σ_W(p)⁻¹ (v − w)` (as an infimum). -/
def Squad (p : Hap → ℝ) : ℝ :=
  sInf ((fun w => (vEpi (theta p) - w) ⬝ᵥ ((SigmaW p)⁻¹ *ᵥ (vEpi (theta p) - w))) ''
    Kquad (theta p))

/-- `N V_pheno(θ) / σ²` for homoscedastic noise `σ²` and cell counts `n_g = N P_g` (eq. var-decomp):
`1/P₁₁ + (θ²/4)(1/P₀₀ + 1/P₂₂) + ((1−θ)²/4)(1/P₀₂ + 1/P₂₀)`. -/
def VphenoN (p : Hap → ℝ) : ℝ :=
  1 / cellProb p (1, 1) +
    theta p ^ 2 / 4 * (1 / cellProb p (0, 0) + 1 / cellProb p (2, 2)) +
    (1 - theta p) ^ 2 / 4 * (1 / cellProb p (0, 2) + 1 / cellProb p (2, 0))

/-- `S_{W₅}(p) = (1 − 2θ)² / [N V_pheno(θ)/σ²]`. -/
def SW5 (p : Hap → ℝ) : ℝ := (1 - 2 * theta p) ^ 2 / VphenoN p

end PhantomEpistasis
