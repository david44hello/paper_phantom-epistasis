# Five Equations Unmask Phantom Gene Interactions Without DNA Sequencing

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/CEEZW.MJGHY  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25457064  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25327476

## Abstract

Pairwise SNP scans often report gene–gene interactions (epistasis) that are really produced by an untagged causal variant in linkage disequilibrium with the two tested markers. Such phantom epistasis has so far been diagnosed with sequencing, imputation or phasing. We determine exactly what the nine unphased two-locus genotype classes prove on their own. Under two-locus Hardy–Weinberg equilibrium, every chromosome-local model built from untagged additive variants, and every purely cis-haplotype model, gives genotype means in one four-dimensional subspace cut out by five parameter-free linear equations, and every point of this subspace comes from a single untagged variant. True additive-by-additive epistasis violates these equations exactly when the two markers are in linkage disequilibrium. At linkage equilibrium it is invisible to genotype means, but a double-heterozygote variance contrast, which cancels all unknown haplotype-specific variances, still separates the two models, and its signal is largest exactly there. Untagged dominance of one sign stays inside a cone given by a 3×3 positive semidefinite Gram condition, which still separates true epistasis whenever the markers are in linkage disequilibrium. With mixed signs, three untagged variants already match true epistasis in genotype means, phased means and the variance contrast, and four match it exactly. Robustness to dominance has a sharp price: the largest normalized Pitman non-centrality drops from 1/4 to 1/64, a 16-fold penalty. Simulations of 547,305 cohorts confirm calibration and the predicted power curves. In 1000 Genomes chromosome 22, 54.8%–72.2% of short-range marker pairs that are nearly mean-blind in one ancestry show substantial linkage disequilibrium in another ancestry. In Geuvadis Europeans (86,964 cis pairs) and 1,814 outbred mice, no naive cis-epistasis hit reaches the dominance-robust statistic value 4, and the cone test avoids a false signal caused by a common deletion at APOBEC3A/APOBEC3B.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_phantom-epistasis/tree/main/lean (Theorems 1, 2A, 2B, 3, 4, 5A, 5B, and 6, stated as 88 theorems and checked with lake comparator using nanoda 0.4.32). They are proved under their stated hypotheses using only Lean's three standard axioms, and no result from the literature is assumed. Theorem 5A is proved for a maximum of the likelihood of the unphased genotype counts. That the EM iteration reaches it is not formalized. In Theorem 5B, S_quad is formalized as the constant defined there. In Theorem 6(1) the two sums are proved to be positive, but not to be the non-centralities of the combined cohorts. The test statistic T_quad, the limit laws of the test statistics, the simulations, the data analyses, and the procedures of the appendix are not formalized. The file lean/CLAIM_MAP.tsv lists every compared theorem with its conditions.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000251&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_phantom-epistasis/

## Contents

- `paper/phantom_epistasis_v2.pdf`: the paper (v2, 23 pages).
- `paper/phantom_epistasis_v2.tex`: its LaTeX source.
- `paper/figs/fig1_before_after.pdf, paper/figs/fig2_pitman_ld.pdf, paper/figs/fig3_geuvadis_apobec.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- The replay archive (data and analysis programs) stays with version 1 on Zenodo: https://doi.org/10.5281/zenodo.25327477 .
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 06:06:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981402** (`2026-12-24 06:27:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
