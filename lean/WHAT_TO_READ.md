# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), the main finite-model results of Theorems 1, 2A, 2B, 3, 4, 5B and 6 of Section 2 of the paper on phantom epistasis, with the omissions listed below. The definitions are in [PhantomEpistasis/Defs/Model.lean](PhantomEpistasis/Defs/Model.lean), [PhantomEpistasis/Defs/Population.lean](PhantomEpistasis/Defs/Population.lean) and [PhantomEpistasis/Defs/Cone.lean](PhantomEpistasis/Defs/Cone.lean), and the statements in [PhantomEpistasis/Paper/Statements.lean](PhantomEpistasis/Paper/Statements.lean). [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the results considered here: the Lean theorem for each formalized claim, or what lies outside the formalization and why.

Every theorem below is proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No other axiom and no cited result is assumed.

## The model

The paper's two-locus diploid model is stated in finite form. A chromosome carries a tag haplotype `h ∈ {00, 01, 10, 11}` and an untagged state `ω` in a finite set, with a joint law `ν(h, ω)` whose tag marginal is the haplotype distribution `p`. The two chromosomes of an individual are independent and identically distributed (two-locus Hardy–Weinberg equilibrium and chromosome locality). The genotype `(G₁, G₂)` is the pair of allele counts. A model gives `y`, the conditional mean of the trait's genetic contribution given both chromosomes' full states. For the cell means (Theorems 1, 2 and 4) the residual only needs conditional mean zero given the genotype, so the nine cell means are finite weighted averages of `y`. For the variance results (Theorem 3 and the variance parts of Theorems 2B and 4) the residual has conditional mean zero and constant variance `σ_ε²` given the states, as in the paper's display (exog). Every conditional mean and variance is a finite sum.

- `cellMean ν y g` and `cellVar ν y σε2 g` are the cell means and variances; `condExp` and `condVar` are conditional moments on an event of ordered diplotypes (for example the cis and trans double heterozygotes).
- `W1`–`W4`, `W5 θ`, `IAA` are the five linear invariants and the corner contrast of Section 2.1; `Lmap θ` is `L(θ)`, `Ladd θ` its kernel `L_add(θ)`, and `theta p = p₀₀p₁₁/(p₀₀p₁₁ + p₀₁p₁₀)`.
- `untaggedAdd β` is the untagged additive architecture of the class `A_add`; `domValue μ₀ a d` the dominance architecture; `bernoulliLaw p q` independent Bernoulli untagged alleles with conditional frequencies `q`.
- `KquadPlus θ` is the set of invariant vectors `domW θ q d` of finitely many dominant variants with `q ∈ [0, 1]` and `d ≥ 0`; `Kquad θ` is it together with its negative.
- `SigmaW p = L(θ) diag(1/P_g) L(θ)ᵀ`, `Squad p` the minimum (infimum) over `Kquad` of `(v − w)ᵀ Σ_W⁻¹ (v − w)` with `v = (0, 0, 0, 0, 1 − 2θ)`, `VphenoN p` and `SW5 p` the normalized forms of Theorem 5B, with cell counts `n_g = N P_g`.

The quantities of Theorem 5B that need positive cell probabilities (`Σ_W`, `S_W₅`, `S_quad`) are stated for haplotype distributions in the open simplex; the bound `S_W₅ ≤ 1/4` is also stated for its closed form on the closed simplex.

## Proved

Section 2.1: `θ` is the cis-phase probability of double heterozygotes, `θ ∈ (0, 1)`, and `1 − 2θ = −D/(p₀₀p₁₁ + p₀₁p₁₀)` (`setup_theta`).

Theorem 1:

- The cell means of a chromosome-local additive model are `2a_h` at the corners, `a_h + a_{h'}` on the edges and `θ(a₀₀ + a₁₁) + (1 − θ)(a₀₁ + a₁₀)` at `(1,1)` (`thm1_cell_means`).
- (1) A nine-cell mean vector arises from some architecture in `A_add` (any `K ≥ 1`, any chromosome law) if and only if it lies in `L_add(θ)` (`thm1_exact_subspace`), and `L_add(θ)` has dimension 4 (`thm1_dim`).
- (2) Every vector of `L_add(θ)` is realized by one binary untagged additive variant with `β_U ≥ 0` and `q_h ∈ [0, 1]` (`thm1_single_variant`; independent Bernoulli alleles form such a law, `bernoulliLaw_spec`).
- (3) Cis-only models: diplotype means, membership in `L_add(θ)` and `I_AA` (`thm1_cis_only`); the matching single variant when `c_max > c_min` (`thm1_cis_single_variant`); the cis-product interaction (`thm1_cis_product`); `I_AA` takes every real value on `L_add(θ)` (`thm1_IAA_arbitrary`).

Theorem 2A: the five invariants under the saturated parameterization (`thm2A_W_saturated`); the direct-dominance-immune contrast and its vanishing on `L_add(θ)` (`thm2A_W5tilde`); pure diploid epistasis, `D = 0 ⟺ θ = ½`, and separation from `L_add(θ)` when `D ≠ 0` and `β_AA ≠ 0` (`thm2A_pure`).

Theorem 2B: under Wright inbreeding with `F ∈ [0, 1)` the cell means, the cis fraction and `W(θ_true) = 0` are unchanged (`thm2B_inbreeding_invariance`); for every valid `F` the diplotype probabilities are nonnegative and `p` is a fixed point of the HWE-EM step (`thm2B_em_fixed_point`); the inbred corner variance `σ_ε² + 2(1 + f_h)v_h` (`thm2B_inbred_corner_variance`); the haplotype-level Wahlund bound with `‖L₁‖₁ = ⋯ = ‖L₄‖₁ = 4`, `‖L₅(θ)‖₁ = 2` (`thm2B_wahlund_bound`); the equal-frequency example with pooled `W₁ = −32/455` (`thm2B_wahlund_example`).

Theorem 3: the variance identity `Δ_Var(1,1) = θ(1 − θ)I_AA²/4` and the four edge identities (`thm3_variance_identity`); `Δ_Var(1,1) = 0` and `Δ_ph = 0` under pure diploid epistasis (`thm3_pure_diploid`); mean–variance complementarity (`thm3_complementarity`); for the chromosome-local additive or cis-only model under Theorem 3's assumptions, `Δ_ph = I_AA/2` (`thm3_phase_contrast`) and switch-error attenuation (`thm3_switch_error`, with the called phase depending on the states only through the true phase); the bound on the attenuation prefactor (`thm3_switch_prefactor`).

Theorem 4: the squared-distance identities (`thm4_W_dom`); uniform sign (`thm4_uniform_sign`); the Gram condition and Euler's quadrilateral inequality (`thm4_gram`), rank at most one for a single variant (`thm4_gram_single`); the converse with at most three same-sign dominant variants (`thm4_gram_converse`) and at most four variants for a full mean vector (`thm4_realize_mean`); the triangle bounds implied by the Gram condition (`thm4_gram_implies`) and the min-path quadrilateral bound (`thm4_quadrilateral`); the identity at `θ = ½` and its sign (`thm4_euler_half`); pure diploid epistasis with `D ≠ 0` and `β_AA ≠ 0` lies outside the cone (`thm4_pure_outside`); the `K = 2` rhombus (`thm4_rhombus`), the `K = 3` construction (`thm4_K3`) and the `K = 4` pointwise identity (`thm4_K4_identity`).

Theorem 5B: singularity cancellation (`thm5B_SW5`); `S_W₅ ≤ ¼` with equality exactly at the two complete-LD points (`thm5B_SW5_bound`); the equal-frequency slice (`thm5B_SW5_slice`); the closed form of `S_quad` on the four-haplotype slice (`thm5B_Squad_slice`) and its cubic peak with the stated numerical values (`thm5B_Squad_slice_peak`); the global bound `S_quad ≤ (1/64)(|1 − 2θ|/max(θ, 1 − θ))² ≤ 1/64` (`thm5B_Squad_global`); the supremum `1/64` over the open simplex, approached along `p_ε = (½ − ε, ¼, ¼, ε)` (`thm5B_Squad_sup`), and every limiting maximizer is one of the four allele relabelings of `(½, ¼, ¼, 0)`: every convergent sequence of interior distributions along which `S_quad → 1/64` converges to one of them (`thm5B_Squad_unique`); the constants of the `D = 0` variance channel (`thm5B_variance_channel`).

Theorem 6: identifiability of `β_AA` in every ancestry with `D_a ≠ 0`, the positive summed `W₅` non-centrality, and `W₅ = 0` for untagged additive architectures (`thm6_multi_ancestry`); the summed `S_quad` non-centrality (`thm6_Squad_pos`).

## Not formalized here

- Theorem 5A (the delta-method variance decomposition) and the asymptotic statements of Theorem 5B (local Pitman alternatives, the Gaussian variance reference of part (4)): these are asymptotic distribution theory. The rows of Theorem 5B prove the normalized finite forms and the constants.
- Theorem 4(2): that the Gram condition is strictly stronger than the quadrilateral and Euler bounds. That it implies them is proved.
- The scope note of Theorem 2B(1): the factor `1 − f_h` and the `O(F)` perturbations of Theorems 3 and 4. The corner variance identity is proved.

Sections 3–7 (simulations and data analyses) are outside the scope of this formalization.

## Where the Lean proof takes another route

- Theorem 4(2), the converse: the printed proof factors the Gram matrix and rescales each coordinate by its range; the Lean proof rescales each coordinate by twice one plus twice the sum of its absolute values over the four points, which stays positive also for constant coordinates.
- Theorem 5B(2): the closed form on the symmetric slice is proved by a weighted residual that attains the dual bound; the cubic maximum by factoring the exact difference at the root and locating the root between rational bounds.
- Theorem 5B(3), the limit along `p_ε`: a sum of squares certifies the supporting contrast, and after cancelling the small cell probabilities the normalized variances have limits 64 and 32 on the two sign branches.
- Theorem 5B(3), the limiting maximizers: varying the common level of the checkerboard residual forces total edge mass `½` at equality, and shifting the midpoint of the single-variant witness forces the two edge groups to have equal mass. A continuous upper bound extends to the boundary, so the four relabelings are pinned down without inverting a singular covariance.

## How the release was checked

All checks ran with Lean 4.35.0 and Mathlib 4.35.0 on the release's Lean files.

- The command of [README.md](README.md), `bash scripts/check.sh`, ran from an empty build directory. It builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for the 48 mapped theorems with [AUDIT.md](AUDIT.md). Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
- Lean's kernel replay (`leanchecker`) re-checked every module that declares a theorem.
- The full export of the library's declarations was checked by seven runs of five independent checkers: Lean's own checker in default and paranoid mode, lean4lean, con-leche, con-ron, and NanoDa in two versions (the version bundled with the comparator, and NanoDa 0.4.32). All seven checker runs passed.
- `lake comparator`, in standard and paranoid mode using NanoDa 0.4.32 (see [../comparator/README.md](../comparator/README.md)), confirmed that each of the 48 theorems of `comparator/Challenge.lean` is proved in the library with exactly that statement and only the three standard axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
