# What to read

This guide explains what the Lean files prove about *Five Equations Unmask Phantom Gene Interactions Without DNA Sequencing* and where to look.

## The short version

1. All definitions that the statements use are in one file, `PhantomEpistasis/Defs.lean`. All statements are in `PhantomEpistasis/Paper/Statements.lean`, in the order of the paper.
2. The statements are repeated in `PhantomEpistasisChallenge.lean`, after the definitions, with open proofs. The library proves them under the same names. To trust the statements, read this one file. Lean checks the rest.
3. Theorems 1, 2A, 2B, 3, 4, 5A, 5B and 6 are proved, with the exceptions under "What is not here". There are 88 statements, and all of them are compared.
4. No result of others is assumed, and there is no custom axiom.

## The model

A chromosome carries a tag haplotype `h` (00, 01, 10 or 11) and an untagged state `ω` in a finite set. Its law `ν h ω` has the haplotype frequencies `p`. The two chromosomes of an individual are independent and have the same law. The genotype $(G_1,G_2)$ counts the alleles. A model gives the genetic value `y` as a function of both chromosomes.

- **Finite sums.** `cellMean`, `cellVar`, `condExp` and `condVar` are conditional means and variances, written as finite sums. `trait_cell_mean`, `trait_event_mean`, `trait_moments` and `trait_cell_variance` prove that a random trait on any probability space has these moments, if its residual has mean 0 and, for the variances, constant variance given both chromosomes. `trait_called_mean`, `trait_inbred_mean`, `trait_inbred_variance` and `trait_mixture_mean` do the same for switch errors, inbreeding and mixtures.
- **Invariants.** `W1` to `W4`, `W5 θ` and `IAA` are the five invariants and the corner contrast. `theta p` is the phase probability $p_{00}p_{11}/(p_{00}p_{11}+p_{01}p_{10})$, `Ladd θ` the four-dimensional subspace.
- **Dominance cone.** `Kquad θ` is the set of invariant vectors of finitely many dominant variants of one sign. `Squad p` and `SW5 p` are the constants of Theorem 5B.
- **Sample.** `N` independent individuals, each with a genotype cell and a trait value. `count`, `sampleMean` and `sampleVar` are the usual statistics. `IsMaxLikelihood n p` says that `p` maximizes the likelihood of the unphased counts `n`. `trait_law` connects a random trait with the law of one individual.

## The main theorems

| Paper | Lean | File in `PhantomEpistasis/Proofs` |
| --- | --- | --- |
| Section 2.1 | `setup_theta` | `CellMeans` |
| The model as a random trait | `trait_model_exists`, `trait_cell_mean`, `trait_event_mean`, `trait_moments`, `trait_cell_variance`, `trait_called_mean`, `trait_law`, `trait_inbred_mean`, `trait_inbred_variance`, `trait_mixture_mean` | `Trait`, `TraitMixtures` |
| Theorem 1 (1) | `thm1_cell_means`, `thm1_exact_subspace`, `thm1_dim` | `CellMeans`, `Thm1` |
| Theorem 1 (2) | `thm1_single_variant`, `bernoulliLaw_spec` | `Thm1`, `Bernoulli` |
| Theorem 1 (3) | `thm1_cis_only`, `thm1_cis_single_variant`, `thm1_cis_product`, `thm1_IAA_arbitrary` | `Thm1` |
| Theorem 2A | `thm2A_saturated_unique`, `thm2A_W_saturated`, `thm2A_W5tilde`, `thm2A_pure` | `Thm2`, `Details` |
| Theorem 2B (1) | `thm2B_inbreeding_invariance`, `thm2B_inbred_law`, `thm2B_em_fixed_point`, `thm2B_inbred_corner_variance`, `thm2B_inbred_heterozygosity`, `thm2B_inbred_dVar`, `thm2B_inbred_domW` | `Thm2`, `Inbred` |
| Theorem 2B (2) | `thm2B_wahlund_bound`, `thm2B_wahlund_example` | `Thm2` |
| Theorem 3 (1) and (2) | `thm3_variance_identity`, `thm3_pure_diploid`, `thm3_complementarity` | `SecondMoment`, `Phase`, `Thm3Algebra` |
| Theorem 3 (3) | `thm3_phase_contrast`, `thm3_switch_error`, `thm3_switch_prefactor`, `thm3_switch_monotone` | `Phase`, `Thm3Algebra`, `Details` |
| Theorem 4 (1) | `thm4_W_dom` | `Dominance` |
| Theorem 4 (2): the cone and its converse | `thm4_uniform_sign`, `thm4_gram`, `thm4_gram_single`, `thm4_gram_converse`, `thm4_realize_mean` | `Gram`, `Realize` |
| Theorem 4 (2): weaker bounds | `thm4_gram_implies`, `thm4_quadrilateral`, `thm4_triangle_not_gram`, `thm4_euler_not_gram`, `thm4_euler_half` | `Gram`, `Details`, `Dominance` |
| Theorem 4 (2): separation | `thm4_pure_outside`, `thm4_separation` | `Gram`, `Details` |
| Theorem 4 (3) | `thm4_rhombus`, `thm4_K3`, `thm4_K4_identity`, `thm4_K4_pointwise`, `thm4_K4_same_law` | `Mixed`, `Details` |
| Theorem 5A: the variance formula | `thm5A_given_counts`, `thm5A_exact`, `thm5A_expansion` | `Estimator`, `Expansion` |
| Theorem 5A: the estimate of θ | `thm5A_max_likelihood`, `thm5A_theta_rate`, `thm5A_fisher`, `thm5A_fisher_closed_form` | `Likelihood`, `Fisher`, `FisherMatrix`, `CountLimits`, `Expansion` |
| Theorem 5B: local alternatives | `thm5B_covariance`, `thm5B_local_alternatives` | `Estimator`, `Expansion` |
| Theorem 5B (1) | `thm5B_SW5`, `thm5B_SW5_bound`, `thm5B_SW5_sup`, `thm5B_SW5_slice` | `AdditivePower`, `Details` |
| Theorem 5B (2) | `thm5B_Squad_attained`, `thm5B_Squad_slice`, `thm5B_Squad_slice_peak`, `thm5B_Squad_slice_limit` | `Attained`, `Symmetric`, `AdditivePower`, `Details` |
| Theorem 5B (3) | `thm5B_Squad_global`, `thm5B_Squad_sup`, `thm5B_Squad_unique`, `thm5B_pstar` | `Checkerboard`, `Boundary`, `Unique`, `Details` |
| Theorem 5B (4) | `thm5B_variance_channel`, `thm5B_sample_variance`, `thm5B_normal_cell`, `thm5B_variance_channel_law`, `thm5B_pooled_channel_law` | `AdditivePower`, `SampleVariance`, `Channel` |
| Theorem 6 | `thm6_multi_ancestry`, `thm6_two_ancestries`, `thm6_Squad_pos`, `thm6_noncentrality_pos` | `Ancestry`, `Separation`, `Details` |

`CLAIM_MAP.tsv` lists every claim with its Lean name and its conditions.

## Where the Lean proof differs from the paper

1. **Theorem 4 (2), the converse.** The paper scales each coordinate by its range. The Lean proof scales by a number that is positive also for constant coordinates.
2. **Theorem 5A, the estimate of θ.** No general theorem on maximum-likelihood estimates is used. The squared error of the estimate is at most a constant times the chi-square distance between the observed and the true cell frequencies, for every vector of counts. The EM equations then give the first-order term, with an error of at most a constant times the same distance if no cell is empty.
3. **Theorem 5A, the variance.** Given all genotypes the trait values are independent. The law of total variance over the genotypes gives an exact formula (`thm5A_exact`), and the limit is taken in this formula.
4. **Theorem 5B (2), the closed form.** A weighted residual attains the bound of the dual problem.
5. **Theorem 5B (3), the limit.** A sum of squares certifies the contrast along the path $(\frac12-\varepsilon,\frac14,\frac14,\varepsilon)$.
6. **Theorem 5B (4).** The variance of a sample variance is computed for any law with four moments. For a normal law the excess is 0.

## What is not here

- That fewer variants cannot do what the constructions with $K=2$, $3$ and $4$ variants do in Theorem 4 (3). The constructions are proved.
- That the EM iteration reaches a maximum of the likelihood. The theorems are about a maximum. If no genotype cell is empty, a maximum is a fixed point of the iteration.
- Limit laws of the test statistics (normal or chi-square). The proved non-centralities are quotients of a squared mean and a variance.
- The test statistic that belongs to $S_{\rm quad}$, and its non-centrality. $S_{\rm quad}$ is the constant as the paper defines it.
- Theorem 5B (4) for every scaling $I_{AA}=O(N^{-1/4})$, as the first version of the paper has it. Proved is that it holds for additive or cis-only models with $N^{1/4}I_{AA}$ convergent.
- That the two sums in Theorem 6 (1) are the non-centralities of the combined cohorts. Proved is that they are positive.
- The simulations and data of Sections 3 to 7 and the procedures of the appendix.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
