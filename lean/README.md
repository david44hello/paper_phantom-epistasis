<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000251](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000251&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_phantom-epistasis/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Five Equations Unmask Phantom Gene Interactions Without DNA Sequencing

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_phantom-epistasis).

This folder proves the theorems of Section 2 of the paper, with the exceptions at the end of [WHAT_TO_READ.md](WHAT_TO_READ.md). The subject is the test for an interaction of two genetic markers: which patterns of the nine genotype means can come from untagged variants with additive effects, or with dominance of one sign. All four haplotype frequencies are positive, and the two chromosomes of an individual are independent, unless something else is said.

- **Theorem 1.** The nine genotype means of a model with untagged additive variants form exactly the four-dimensional subspace given by five linear equations. One untagged variant is enough for each point of it. Models in which each haplotype adds its own amount lie in the same subspace.
- **Theorem 2A.** The five equations in terms of the nine usual interaction parameters. An interaction of the form $\beta_{AA}G_1G_2$ with $\beta_{AA}\neq0$ violates them exactly if the markers are in linkage disequilibrium.
- **Theorem 2B.** Inbreeding with $F\in[0,1)$ leaves the means of additive models in the subspace. For a mixture of subpopulations without genetic effects inside them, each of the five invariants is at most an explicit bound in absolute value.
- **Theorem 3.** For additive models with a residual that has mean 0 and constant variance given both haplotypes and all untagged alleles, the variance in the double heterozygotes exceeds a weighted mean of the corner variances by exactly $\theta(1-\theta)I_{AA}^2/4$. For $\beta_{AA}G_1G_2$ with such a residual this contrast is 0.
- **Theorem 4.** Untagged dominance of one sign stays in a cone given by a $3\times3$ positive semidefinite matrix, and every vector of this cone comes from at most three variants. The interaction $\beta_{AA}G_1G_2$ lies outside if $D\neq0$ and $\beta_{AA}\neq0$. With both signs, three variants match $-G_1G_2$ in the genotype means, the phased means and the variance contrast, and four match $G_1G_2$ with probability one.
- **Theorem 5A.** For a trait with a finite second moment the variance of the estimated fifth invariant splits into a part from the trait and a part from the estimated phase probability, up to $o(1/N)$. The second part has the Fisher information of the unphased genotypes. Both are proved for the maximum-likelihood estimate, given that no genotype cell is empty.
- **Theorem 5B.** Given that no genotype cell is empty, for a pure interaction $\beta_{AA}G_1G_2$ with $\beta_{AA}=\delta/\sqrt N$, equal cell variances $\sigma^2>0$ and a maximum-likelihood estimate of the phase probability the non-centrality of the estimated fifth invariant tends to $(\delta/\sigma)^2S_{W_5}$. The constants $S_{W_5}$ and $S_{\rm quad}$ have the suprema $1/4$ and $1/64$. The variance contrast at linkage equilibrium and allele frequencies $1/2$ has an asymptotic non-centrality, for additive models with finite fourth moments under local scaling, given cell counts $n_g$ with $n_g/N\to P_g$.
- **Theorem 6.** If several ancestries have the same pure interaction $\beta_{AA}G_1G_2$, each one with $D_a\neq0$ determines $\beta_{AA}$. For a positive total sample size, positive noise in each ancestry and nonnegative weights the summed non-centralities are positive if $\beta_{AA}\neq0$ and one ancestry with $D_a\neq0$ has positive weight.

**What is assumed.** No result of others and no custom axiom. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the conditions of each theorem, and [AUDIT_NOTES.md](AUDIT_NOTES.md) explains where a condition of the paper had to be made precise.

All proofs use only Lean's three standard axioms. The one file with open proofs is `PhantomEpistasisChallenge.lean`. It states the compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The last line must be `PASS Build, source scan and mapped declaration audit.` The script scans the sources, builds the library and `PhantomEpistasisSolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `PhantomEpistasisChallenge`. The comparator checks that file separately.

The library depends on Mathlib only.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
