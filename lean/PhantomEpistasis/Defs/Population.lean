-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis.Defs.Model

/-!
# Definitions: phase classes, switch error, Wright inbreeding, HWE-EM, and Wahlund mixtures

* `IsCis h h'` / `IsTrans h h'`: the ordered double-heterozygote diplotypes in phase `{00, 11}` /
  `{01, 10}`; `dVar` is the double-heterozygote variance contrast `Δ_Var(1,1)` (eq. dvar).
* `calledMean`: `E[Y | Ẑ = called]` among double heterozygotes when the called phase `Ẑ` depends on
  the states only through the true phase `Z`, with symmetric switch error `psw`.
* `inbredCellMean`: cell means under homogeneous Wright inbreeding (with probability `F` the two
  chromosomes are identical by descent, sharing both the tag haplotype and the untagged state);
  `inbredCellProb` its genotype-cell probabilities; `emStep` one population HWE-EM step.
* `mixCellMean`, `mixPost`, `tvDist`: a mixture of panmictic subpopulations with zero genetic effect
  inside each (paper, Theorem 2B(2)).
-/

@[expose] public noncomputable section

namespace PhantomEpistasis

open Finset

/-! ## Phase classes of double heterozygotes -/

/-- The ordered diplotype `(h, h')` is a cis (coupling) double heterozygote, `{h, h'} = {00, 11}`. -/
def IsCis (h h' : Hap) : Prop := (h = (0, 0) ∧ h' = (1, 1)) ∨ (h = (1, 1) ∧ h' = (0, 0))

/-- The ordered diplotype `(h, h')` is a trans (repulsion) double heterozygote,
`{h, h'} = {01, 10}`. -/
def IsTrans (h h' : Hap) : Prop := (h = (0, 1) ∧ h' = (1, 0)) ∨ (h = (1, 0) ∧ h' = (0, 1))

instance : DecidableRel IsCis := fun h h' => by unfold IsCis; infer_instance

instance : DecidableRel IsTrans := fun h h' => by unfold IsTrans; infer_instance

variable {Ω : Type*} [Fintype Ω]

/-- The double-heterozygote variance contrast `Δ_Var(1,1) = σ²₁₁ − σ̄²_{θ-corner}` (eq. dvar). -/
def dVar (θ : ℝ) (σ2 : Cell → ℝ) : ℝ :=
  σ2 (1, 1) - (θ / 2 * (σ2 (0, 0) + σ2 (2, 2)) + (1 - θ) / 2 * (σ2 (0, 2) + σ2 (2, 0)))

/-- The phased double-heterozygote contrast `Δ_ph = E[Y | Z = cis] − E[Y | Z = trans]`. -/
def phaseContrast (ν : Hap → Ω → ℝ) (y : Hap → Ω → Hap → Ω → ℝ) : ℝ :=
  condExp ν IsCis y - condExp ν IsTrans y

/-- `P(Ẑ = zhat | Z = z)` under symmetric switch error `psw` (`true` = cis). -/
def switchKernel (psw : ℝ) (z zhat : Bool) : ℝ := if z = zhat then 1 - psw else psw

/-- `E[Y | Ẑ = zhat]` among double heterozygotes, when the called phase `Ẑ` depends on the states only
through the true phase `Z` (genotype-only phasing) with symmetric switch error `psw`. -/
def calledMean (ν : Hap → Ω → ℝ) (y : Hap → Ω → Hap → Ω → ℝ) (psw : ℝ) (zhat : Bool) : ℝ :=
  (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = (1, 1) then
      ν h ω * ν h' ω' * switchKernel psw (decide (IsCis h h')) zhat * y h ω h' ω' else 0) /
    (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = (1, 1) then
      ν h ω * ν h' ω' * switchKernel psw (decide (IsCis h h')) zhat else 0)

/-! ## Homogeneous Wright inbreeding and HWE-EM -/

variable [DecidableEq Ω]

/-- The joint weight of the two chromosomes' full states under homogeneous Wright inbreeding with
parameter `F`: `(1 − F) ν(h,ω) ν(h',ω') + F ν(h,ω) 1{(h,ω) = (h',ω')}`. -/
def inbredWeight (F : ℝ) (ν : Hap → Ω → ℝ) (h : Hap) (ω : Ω) (h' : Hap) (ω' : Ω) : ℝ :=
  (1 - F) * (ν h ω * ν h' ω') + if h = h' ∧ ω = ω' then F * ν h ω else 0

/-- Cell means `E[Y | G = g]` under homogeneous Wright inbreeding with parameter `F`. -/
def inbredCellMean (F : ℝ) (ν : Hap → Ω → ℝ) (y : Hap → Ω → Hap → Ω → ℝ) (g : Cell) : ℝ :=
  (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = g then inbredWeight F ν h ω h' ω' * y h ω h' ω' else 0) /
    (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = g then inbredWeight F ν h ω h' ω' else 0)

/-- Cell variances `Var(Y | G = g)` under homogeneous Wright inbreeding with parameter `F`, when the
residual has conditional variance `σε2` given the states. -/
def inbredCellVar (F : ℝ) (ν : Hap → Ω → ℝ) (y : Hap → Ω → Hap → Ω → ℝ) (σε2 : ℝ) (g : Cell) : ℝ :=
  (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = g then
      inbredWeight F ν h ω h' ω' * (y h ω h' ω' ^ 2 + σε2) else 0) /
    (∑ h, ∑ ω, ∑ h', ∑ ω', if geno h h' = g then inbredWeight F ν h ω h' ω' else 0) -
    inbredCellMean F ν y g ^ 2

/-- Genotype-cell probabilities under homogeneous Wright inbreeding:
`P_g = ∑_{geno h h' = g} ((1 − F) p_h p_{h'} + F p_h 1{h = h'})`. -/
def inbredCellProb (F : ℝ) (p : Hap → ℝ) (g : Cell) : ℝ :=
  ∑ h, ∑ h', if geno h h' = g then (1 - F) * (p h * p h') + (if h = h' then F * p h else 0) else 0

/-- One population HWE-EM step: the new frequency of `h` is half the expected number of copies of
`h` per individual, given genotype-cell probabilities `P` and cis-phase probability `θ` for double
heterozygotes (eq. em-fixed for `h = 00`). -/
def emStep (P : Cell → ℝ) (θ : ℝ) (h : Hap) : ℝ :=
  if h = (0, 0) then (2 * P (0, 0) + P (0, 1) + P (1, 0) + P (1, 1) * θ) / 2
  else if h = (0, 1) then (2 * P (0, 2) + P (0, 1) + P (1, 2) + P (1, 1) * (1 - θ)) / 2
  else if h = (1, 0) then (2 * P (2, 0) + P (1, 0) + P (2, 1) + P (1, 1) * (1 - θ)) / 2
  else (2 * P (2, 2) + P (1, 2) + P (2, 1) + P (1, 1) * θ) / 2

/-! ## Mixtures of panmictic subpopulations (Wahlund) -/

variable {S : Type*} [Fintype S]

/-- Pooled cell mean of a mixture with weights `π`, subpopulation haplotype laws `ps s` (HWE inside
each) and baseline means `m0 s` (zero genetic effect inside each subpopulation). -/
def mixCellMean (π : S → ℝ) (ps : S → Hap → ℝ) (m0 : S → ℝ) (g : Cell) : ℝ :=
  (∑ s, π s * cellProb (ps s) g * m0 s) / ∑ s, π s * cellProb (ps s) g

/-- Posterior subpopulation weights `π(s | g) = π_s P_g^(s) / ∑_{s'} π_{s'} P_g^(s')`. -/
def mixPost (π : S → ℝ) (ps : S → Hap → ℝ) (g : Cell) (s : S) : ℝ :=
  π s * cellProb (ps s) g / ∑ s', π s' * cellProb (ps s') g

/-- Total variation distance `TV(ν, π) = ½ ∑ₛ |νₛ − πₛ|`. -/
def tvDist (ν π : S → ℝ) : ℝ := (1 / 2) * ∑ s, |ν s - π s|

end PhantomEpistasis
