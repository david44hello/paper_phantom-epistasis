-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PhantomEpistasis

#check @PhantomEpistasis.setup_theta
#print axioms PhantomEpistasis.setup_theta
#check @PhantomEpistasis.trait_model_exists
#print axioms PhantomEpistasis.trait_model_exists
#check @PhantomEpistasis.trait_cell_mean
#print axioms PhantomEpistasis.trait_cell_mean
#check @PhantomEpistasis.trait_event_mean
#print axioms PhantomEpistasis.trait_event_mean
#check @PhantomEpistasis.trait_moments
#print axioms PhantomEpistasis.trait_moments
#check @PhantomEpistasis.trait_cell_variance
#print axioms PhantomEpistasis.trait_cell_variance
#check @PhantomEpistasis.trait_called_mean
#print axioms PhantomEpistasis.trait_called_mean
#check @PhantomEpistasis.trait_inbred_mean
#print axioms PhantomEpistasis.trait_inbred_mean
#check @PhantomEpistasis.trait_inbred_variance
#print axioms PhantomEpistasis.trait_inbred_variance
#check @PhantomEpistasis.trait_mixture_mean
#print axioms PhantomEpistasis.trait_mixture_mean
#check @PhantomEpistasis.trait_law
#print axioms PhantomEpistasis.trait_law
#check @PhantomEpistasis.thm1_cell_means
#print axioms PhantomEpistasis.thm1_cell_means
#check @PhantomEpistasis.thm1_exact_subspace
#print axioms PhantomEpistasis.thm1_exact_subspace
#check @PhantomEpistasis.thm1_dim
#print axioms PhantomEpistasis.thm1_dim
#check @PhantomEpistasis.bernoulliLaw_spec
#print axioms PhantomEpistasis.bernoulliLaw_spec
#check @PhantomEpistasis.thm1_single_variant
#print axioms PhantomEpistasis.thm1_single_variant
#check @PhantomEpistasis.thm1_cis_only
#print axioms PhantomEpistasis.thm1_cis_only
#check @PhantomEpistasis.thm1_cis_single_variant
#print axioms PhantomEpistasis.thm1_cis_single_variant
#check @PhantomEpistasis.thm1_cis_product
#print axioms PhantomEpistasis.thm1_cis_product
#check @PhantomEpistasis.thm1_IAA_arbitrary
#print axioms PhantomEpistasis.thm1_IAA_arbitrary
#check @PhantomEpistasis.thm2A_saturated_unique
#print axioms PhantomEpistasis.thm2A_saturated_unique
#check @PhantomEpistasis.thm2A_W_saturated
#print axioms PhantomEpistasis.thm2A_W_saturated
#check @PhantomEpistasis.thm2A_W5tilde
#print axioms PhantomEpistasis.thm2A_W5tilde
#check @PhantomEpistasis.thm2A_pure
#print axioms PhantomEpistasis.thm2A_pure
#check @PhantomEpistasis.thm2B_inbreeding_invariance
#print axioms PhantomEpistasis.thm2B_inbreeding_invariance
#check @PhantomEpistasis.thm2B_inbred_law
#print axioms PhantomEpistasis.thm2B_inbred_law
#check @PhantomEpistasis.thm2B_em_fixed_point
#print axioms PhantomEpistasis.thm2B_em_fixed_point
#check @PhantomEpistasis.thm2B_inbred_corner_variance
#print axioms PhantomEpistasis.thm2B_inbred_corner_variance
#check @PhantomEpistasis.thm2B_inbred_heterozygosity
#print axioms PhantomEpistasis.thm2B_inbred_heterozygosity
#check @PhantomEpistasis.thm2B_inbred_dVar
#print axioms PhantomEpistasis.thm2B_inbred_dVar
#check @PhantomEpistasis.thm2B_inbred_domW
#print axioms PhantomEpistasis.thm2B_inbred_domW
#check @PhantomEpistasis.thm2B_wahlund_bound
#print axioms PhantomEpistasis.thm2B_wahlund_bound
#check @PhantomEpistasis.thm2B_wahlund_example
#print axioms PhantomEpistasis.thm2B_wahlund_example
#check @PhantomEpistasis.thm3_variance_identity
#print axioms PhantomEpistasis.thm3_variance_identity
#check @PhantomEpistasis.thm3_pure_diploid
#print axioms PhantomEpistasis.thm3_pure_diploid
#check @PhantomEpistasis.thm3_complementarity
#print axioms PhantomEpistasis.thm3_complementarity
#check @PhantomEpistasis.thm3_phase_contrast
#print axioms PhantomEpistasis.thm3_phase_contrast
#check @PhantomEpistasis.thm3_switch_error
#print axioms PhantomEpistasis.thm3_switch_error
#check @PhantomEpistasis.thm3_switch_prefactor
#print axioms PhantomEpistasis.thm3_switch_prefactor
#check @PhantomEpistasis.thm3_switch_monotone
#print axioms PhantomEpistasis.thm3_switch_monotone
#check @PhantomEpistasis.thm4_W_dom
#print axioms PhantomEpistasis.thm4_W_dom
#check @PhantomEpistasis.thm4_uniform_sign
#print axioms PhantomEpistasis.thm4_uniform_sign
#check @PhantomEpistasis.thm4_gram
#print axioms PhantomEpistasis.thm4_gram
#check @PhantomEpistasis.thm4_gram_single
#print axioms PhantomEpistasis.thm4_gram_single
#check @PhantomEpistasis.thm4_gram_converse
#print axioms PhantomEpistasis.thm4_gram_converse
#check @PhantomEpistasis.thm4_realize_mean
#print axioms PhantomEpistasis.thm4_realize_mean
#check @PhantomEpistasis.thm4_gram_implies
#print axioms PhantomEpistasis.thm4_gram_implies
#check @PhantomEpistasis.thm4_quadrilateral
#print axioms PhantomEpistasis.thm4_quadrilateral
#check @PhantomEpistasis.thm4_triangle_not_gram
#print axioms PhantomEpistasis.thm4_triangle_not_gram
#check @PhantomEpistasis.thm4_euler_not_gram
#print axioms PhantomEpistasis.thm4_euler_not_gram
#check @PhantomEpistasis.thm4_euler_half
#print axioms PhantomEpistasis.thm4_euler_half
#check @PhantomEpistasis.thm4_pure_outside
#print axioms PhantomEpistasis.thm4_pure_outside
#check @PhantomEpistasis.thm4_separation
#print axioms PhantomEpistasis.thm4_separation
#check @PhantomEpistasis.thm4_rhombus
#print axioms PhantomEpistasis.thm4_rhombus
#check @PhantomEpistasis.thm4_K3
#print axioms PhantomEpistasis.thm4_K3
#check @PhantomEpistasis.thm4_K4_identity
#print axioms PhantomEpistasis.thm4_K4_identity
#check @PhantomEpistasis.thm4_K4_pointwise
#print axioms PhantomEpistasis.thm4_K4_pointwise
#check @PhantomEpistasis.thm4_K4_same_law
#print axioms PhantomEpistasis.thm4_K4_same_law
#check @PhantomEpistasis.thm5A_given_counts
#print axioms PhantomEpistasis.thm5A_given_counts
#check @PhantomEpistasis.thm5A_exact
#print axioms PhantomEpistasis.thm5A_exact
#check @PhantomEpistasis.thm5A_max_likelihood
#print axioms PhantomEpistasis.thm5A_max_likelihood
#check @PhantomEpistasis.thm5A_theta_rate
#print axioms PhantomEpistasis.thm5A_theta_rate
#check @PhantomEpistasis.thm5A_expansion
#print axioms PhantomEpistasis.thm5A_expansion
#check @PhantomEpistasis.thm5A_fisher
#print axioms PhantomEpistasis.thm5A_fisher
#check @PhantomEpistasis.thm5A_fisher_closed_form
#print axioms PhantomEpistasis.thm5A_fisher_closed_form
#check @PhantomEpistasis.thm5B_covariance
#print axioms PhantomEpistasis.thm5B_covariance
#check @PhantomEpistasis.thm5B_local_alternatives
#print axioms PhantomEpistasis.thm5B_local_alternatives
#check @PhantomEpistasis.thm5B_SW5
#print axioms PhantomEpistasis.thm5B_SW5
#check @PhantomEpistasis.thm5B_SW5_bound
#print axioms PhantomEpistasis.thm5B_SW5_bound
#check @PhantomEpistasis.thm5B_SW5_sup
#print axioms PhantomEpistasis.thm5B_SW5_sup
#check @PhantomEpistasis.thm5B_SW5_slice
#print axioms PhantomEpistasis.thm5B_SW5_slice
#check @PhantomEpistasis.thm5B_Squad_attained
#print axioms PhantomEpistasis.thm5B_Squad_attained
#check @PhantomEpistasis.thm5B_Squad_slice
#print axioms PhantomEpistasis.thm5B_Squad_slice
#check @PhantomEpistasis.thm5B_Squad_slice_peak
#print axioms PhantomEpistasis.thm5B_Squad_slice_peak
#check @PhantomEpistasis.thm5B_Squad_slice_limit
#print axioms PhantomEpistasis.thm5B_Squad_slice_limit
#check @PhantomEpistasis.thm5B_Squad_global
#print axioms PhantomEpistasis.thm5B_Squad_global
#check @PhantomEpistasis.thm5B_Squad_sup
#print axioms PhantomEpistasis.thm5B_Squad_sup
#check @PhantomEpistasis.thm5B_Squad_unique
#print axioms PhantomEpistasis.thm5B_Squad_unique
#check @PhantomEpistasis.thm5B_pstar
#print axioms PhantomEpistasis.thm5B_pstar
#check @PhantomEpistasis.thm5B_variance_channel
#print axioms PhantomEpistasis.thm5B_variance_channel
#check @PhantomEpistasis.thm5B_sample_variance
#print axioms PhantomEpistasis.thm5B_sample_variance
#check @PhantomEpistasis.thm5B_normal_cell
#print axioms PhantomEpistasis.thm5B_normal_cell
#check @PhantomEpistasis.thm5B_variance_channel_law
#print axioms PhantomEpistasis.thm5B_variance_channel_law
#check @PhantomEpistasis.thm5B_pooled_channel_law
#print axioms PhantomEpistasis.thm5B_pooled_channel_law
#check @PhantomEpistasis.thm6_multi_ancestry
#print axioms PhantomEpistasis.thm6_multi_ancestry
#check @PhantomEpistasis.thm6_two_ancestries
#print axioms PhantomEpistasis.thm6_two_ancestries
#check @PhantomEpistasis.thm6_Squad_pos
#print axioms PhantomEpistasis.thm6_Squad_pos
#check @PhantomEpistasis.thm6_noncentrality_pos
#print axioms PhantomEpistasis.thm6_noncentrality_pos
