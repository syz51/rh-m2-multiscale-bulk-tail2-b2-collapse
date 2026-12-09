/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Headline
import MultiscaleBulk.KnownExternalInputs

/-!
# Standard-Axiom Audit (`VerifyAxioms.lean`)

Prints the exact axiom footprint of all 15 Table-A comparator-verified theorems, all 4 raw-Mathlib
Table-A headline theorems, and all 5 strictly segregated Table-B formalized known external
prerequisites (expected subset of `{propext, Classical.choice, Quot.sound}`).
-/

-- Table A — Shard 1: Optimal-λ_* B₂(C₀) Closure, Peeled Shells & B_{2q}
#print axioms MultiscaleBulk.Paper.thm1_opt_lambda_b2_closure
#print axioms MultiscaleBulk.Paper.thm1_peeled_b2r_and_pair_shell
#print axioms MultiscaleBulk.Paper.thm1_b2q_critical_curve
#print axioms MultiscaleBulk.Paper.thm1_b2_sharp_theta_gt_one
#print axioms MultiscaleBulk.Paper.thm1_growing_C0_ceilings

-- Table A — Shard 2: Multi-Scale Bulk, Shaved (log C₁)^4 Harper & Whitney Wall
#print axioms MultiscaleBulk.Paper.thm2_multiscale_bulk_closure
#print axioms MultiscaleBulk.Paper.thm2_shrinking_window_embedding
#print axioms MultiscaleBulk.Paper.thm2_shaved_harper_polylog4
#print axioms MultiscaleBulk.Paper.thm2_whitney_jump_linear_wall
#print axioms MultiscaleBulk.Paper.prop_weight_2F1_and_L1_variance

-- Table A — Shard 3: Check #10 / Repaired Adv A, Close-Pair Wall Z_pair & GUE Hölder Gap
#print axioms MultiscaleBulk.Paper.thm3_check10_refutation_and_repaired_advA
#print axioms MultiscaleBulk.Paper.thm3_close_pair_wall_10rh
#print axioms MultiscaleBulk.Paper.thm3_beta_repulsion_gue_holder_gap

-- Table A — Shard 4: Substantive Tail-1 Coupling Obstructions
#print axioms MultiscaleBulk.Paper.thm4_gaussian_copula_conditional_shift
#print axioms MultiscaleBulk.Paper.thm4_saddle_decoupled_transition

-- Table A — Zero-Custom-Def Raw-Mathlib Headline Showcase
#print axioms MultiscaleBulk.Headline.headline_thm1_opt_lambda_b2_closure
#print axioms MultiscaleBulk.Headline.headline_thm2_shaved_harper_and_whitney
#print axioms MultiscaleBulk.Headline.headline_thm3_check10_advA_and_pair_wall
#print axioms MultiscaleBulk.Headline.headline_thm4_tail1_coupling_obstructions

-- Table B — Formalized Known / Classical Prerequisites (strictly excluded from Table A)
#print axioms MultiscaleBulk.KnownExternalInputs.known_littlewood_b2_ceiling
#print axioms MultiscaleBulk.KnownExternalInputs.known_ccm_short_interval_zero_count
#print axioms MultiscaleBulk.KnownExternalInputs.known_bfh_thm13_horizontal_moment
#print axioms MultiscaleBulk.KnownExternalInputs.known_companion_khalf_micro_window_bridge
#print axioms MultiscaleBulk.KnownExternalInputs.known_harper_bfm_base_inputs
