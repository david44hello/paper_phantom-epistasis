# Lean proofs: the mathematical theory of phantom epistasis

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_phantom-epistasis).

This folder proves in Lean 4, with Lean's mathematical library, the main results of Theorems 1, 2A, 2B, 3, 4, 5B and 6 of the paper, for the paper's two-locus diploid model in finite form: the exact four-dimensional phantom-epistasis subspace and its single-variant converse, the saturated decomposition with inbreeding invariance and the Wahlund bound, the double-heterozygote variance identity and switch-error attenuation, the Gram dominance cone with its converse and the mixed-sign constructions, the non-centrality bounds `S_W5 ≤ 1/4` and `S_quad ≤ 1/64` with the supremum `1/64`, and multi-ancestry identifiability. They are proved from Lean's three standard axioms, with no other axiom and no cited result assumed. Theorem 5A and the asymptotic statements of Theorem 5B are not formalized here.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 48 distinct declarations across 48 mapped rows (7 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
