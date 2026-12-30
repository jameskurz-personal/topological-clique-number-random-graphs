module

public import TCLGnp

/-!
# Comprehensive Axiom Audit for `TCLGnp`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Audits all 35 public theorems across `TCLGnp.DeterministicCore` (17 theorems) and
`TCLGnp.ProbabilityCore` (18 theorems). Every declaration must depend strictly on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]` (or no axioms).
-/

-- Part 1: DeterministicCore (17 theorems)
#print axioms TCLGnp.card_orderedPairs
#print axioms TCLGnp.inducedEdges_add_nonEdges
#print axioms TCLGnp.inducedEdges_le_choose
#print axioms TCLGnp.handshaking_induced
#print axioms TCLGnp.inducedEdges_erase
#print axioms TCLGnp.inducedEdges_insert
#print axioms TCLGnp.maxInducedEdges_mono
#print axioms TCLGnp.maxInducedEdges_step_avg
#print axioms TCLGnp.F_step_bounds
#print axioms TCLGnp.F_strictAnti
#print axioms TCLGnp.deficitF_nonneg_iff_le_thresholdT
#print axioms TCLGnp.subdivision_forces_F_nonneg
#print axioms TCLGnp.tcl_le_T
#print axioms TCLGnp.firstMaximizer_delete_disjoint
#print axioms TCLGnp.maximizer_swap_ineq
#print axioms TCLGnp.exists_greedy_matching
#print axioms TCLGnp.hall_matching_rounding

-- Part 2: ProbabilityCore (18 theorems)
#print axioms TCLGnp.cubeWeight_sum_one
#print axioms TCLGnp.cubeExpect_indicator_mul_flipDiff
#print axioms TCLGnp.talagrandDeriv_L2_sq
#print axioms TCLGnp.talagrandDeriv_L1
#print axioms TCLGnp.influence_sum_le_expect
#print axioms TCLGnp.symmetric_influence_bound
#print axioms TCLGnp.talagrand_norm_ratio
#print axioms TCLGnp.maxInducedEdges_config_mono_and_lip
#print axioms TCLGnp.pivotal_edge_mem_every_maximizer
#print axioms TCLGnp.second_moment_poly_identity
#print axioms TCLGnp.second_moment_poly_nonpos
#print axioms TCLGnp.overlap_uncancelled_coeff
#print axioms TCLGnp.likelihood_ratio_one_edge
#print axioms TCLGnp.likelihood_ratio_prod_bound
#print axioms TCLGnp.theoremD_inner_exponent
#print axioms TCLGnp.theoremD_outer_inner_balance
#print axioms TCLGnp.theoremD_gap_exponent
#print axioms TCLGnp.theoremD_balance_optimal
