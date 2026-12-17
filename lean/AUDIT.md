# Kernel axiom audit

Lean reported dependencies for 48 distinct declarations in 48 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 7.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `PhantomEpistasis.bernoulliLaw_spec` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.setup_theta` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm1_IAA_arbitrary` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm1_cell_means` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm1_cis_only` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm1_cis_product` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm1_cis_single_variant` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm1_dim` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm1_exact_subspace` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm1_single_variant` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm2A_W5tilde` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm2A_W_saturated` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm2A_pure` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm2B_em_fixed_point` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm2B_inbred_corner_variance` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm2B_inbreeding_invariance` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm2B_wahlund_bound` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm2B_wahlund_example` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm3_complementarity` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm3_phase_contrast` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm3_pure_diploid` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm3_switch_error` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm3_switch_prefactor` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm3_variance_identity` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm4_K3` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm4_K4_identity` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm4_W_dom` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm4_euler_half` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm4_gram` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm4_gram_converse` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm4_gram_implies` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm4_gram_single` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm4_pure_outside` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm4_quadrilateral` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm4_realize_mean` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm4_rhombus` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm4_uniform_sign` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm5B_SW5` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm5B_SW5_bound` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm5B_SW5_slice` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm5B_Squad_global` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm5B_Squad_slice` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm5B_Squad_slice_peak` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm5B_Squad_sup` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm5B_Squad_unique` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm5B_variance_channel` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm6_Squad_pos` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `PhantomEpistasis.thm6_multi_ancestry` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
