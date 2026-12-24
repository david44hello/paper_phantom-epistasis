# Notes on scope

## Results of others

None is assumed. The theorems have no hypothesis that stands for a published result, and the library declares no axiom. The first-order formula for the variance of the maximum-likelihood estimate (Theorem 5A) is proved here from the likelihood equations.

## Conditions that are more precise than in the first version of the paper

1. **Theorem 5A, the event.** A sample mean needs at least one individual. The variances of Theorem 5A are therefore variances given that no genotype cell is empty. The probability of an empty cell is $O(1/N^2)$ by a lemma of the library.
2. **Theorem 5A, the estimate.** The estimate of $\theta$ is computed from a maximum of the likelihood of the unphased genotype counts (`IsMaxLikelihood`). If no genotype cell is empty, every maximum is a fixed point of the EM iteration (`thm5A_max_likelihood`). That the iteration reaches a maximum from a given start is not proved.
3. **Theorem 5A, the counts.** In `thm5A_expansion` the part $V_{\rm pheno}(\theta)$ is taken at the expected counts $n_g=NP_g$. In `thm5A_exact` it is the mean of $V_{\rm pheno}(\hat\theta)$ at the random counts, and then there is no remainder.
4. **Theorem 5B, first lines.** The local alternatives are pure $G_1G_2$ interactions with $\beta_{AA}=\delta/\sqrt N$. All other interaction and dominance parameters are 0.
5. **Theorem 5B (4).** The variances of the cells tend to $\sigma^2>0$ and the fourth-moment excess tends to 0. These are two assumptions of their own. The convergence $N^{1/4}I_{AA}\to c$ is the local scaling. The first version of the paper has only $I_{AA}=O(N^{-1/4})$. The model is additive or cis-only, as in Theorem 3. For a pure interaction the contrast is 0 (Theorem 3 (1)).
6. **Theorem 2A (2).** Pure epistasis lies outside $L_{\rm add}(\theta)$ for $D\neq0$ only if $\beta_{AA}\neq0$.
7. **Theorem 6 (1).** The sums are positive if one ancestry with $D_a\neq0$ has positive weight. Each ancestry may have its own noise $\sigma_a$. Then the sum has the factor $(\beta_{AA}/\sigma_a)^2$ in each term.

## Conventions

- `Hap` and `Cell` are pairs of numbers. `geno h h'` is the genotype of the two haplotypes.
- `ChromLaw Ω p` is a law of one chromosome: haplotype and untagged state in a finite set `Ω`, with the haplotype frequencies `p`.
- `cellMean`, `cellVar`, `condExp` and `condVar` are finite sums. The theorems `trait_...` prove that they are the conditional means and variances of a random trait on any probability space, if the residual has mean 0 and, for the variances, constant variance given both chromosomes.
- `σε2` is the variance of the residual. The theorems with finite sums assume `0 ≤ σε2`, although their proofs do not need it. In the theorems about a random trait it is the conditional variance of the residual.
- `sampleLaw Q N` is the law of `N` independent individuals with the law `Q` of (genotype cell, trait value).
- `filled N` is the event that no genotype cell is empty. `countsAre N n` is the event that the counts are `n`.
- `phat` is any function that gives a maximum of the likelihood for each vector of counts. The maximum need not be unique, and the theorems hold for every choice.
- `gradient` and `fisherInfo` use the three free coordinates $(p_{00},p_{01},p_{10})$. The derivatives are Lean's derivatives of the functions, not formulas that were computed by hand.
- `Squad` is an infimum. `thm5B_Squad_attained` proves that it is a minimum.
- "Non-centrality" is the square of the mean divided by the variance. The formalization states no limit law of a test statistic. `SW5` and `Squad` are constants that depend on $\mathbf p$ only. The non-centrality has the factor $(\delta/\sigma)^2$ or $(\beta_{AA}/\sigma_a)^2$ in addition.

## Lean's default values

- A quotient with denominator 0 is 0. `theta p` has the denominator $p_{00}p_{11}+p_{01}p_{10}$, which is positive for positive frequencies. A maximum of the likelihood can lie on the boundary if a cell is empty, and there `theta` can be 0/0. All theorems about the maximum-likelihood estimate of $\theta$ are therefore given that no cell is empty. Then the maximum has positive frequencies (`thm5A_max_likelihood`).
- `sampleMean` is 0 for an empty cell, and `sampleVar` is 0 for a cell with one individual. The theorems about them assume counts of at least 1 and at least 2.
- An integral of a function that is not integrable is 0. The theorems about a trait assume an integrable trait, or a finite second or fourth moment.
- A derivative is 0 where the function has none. For positive frequencies all functions in `gradient` are differentiable. The proofs compute these derivatives.
- The conditional law given an event of probability 0 is the zero measure. The events have positive probability in the theorems, by assumption or by a proof. For $N<9$ the event `filled N` is empty. The limit theorems are about large $N$, and `thm5A_exact` assumes $N\geq9$.
- The inverse of a matrix without an inverse is 0. `thm5A_fisher` proves that the Fisher matrix is positive definite, and `thm5B_Squad_attained` that `SigmaW p`, whose inverse is in `Squad`, is positive definite for positive frequencies.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
