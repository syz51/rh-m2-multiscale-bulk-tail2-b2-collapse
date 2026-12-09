/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Headline

/-!
# Standard-Axiom Audit (`VerifyAxioms.lean`)

Prints the exact axiom footprint of all 19 comparator-verified theorems and all 4 raw-Mathlib
headline theorems (expected subset of `{propext, Classical.choice, Quot.sound}`).
-/

-- Shard 1: Multi-Scale Bulk Closure & Optimal-λ Tail-2 Law
#print axioms MultiscaleBulk.Paper.thm1_multiscale_bulk_closure
#print axioms MultiscaleBulk.Paper.thm1_shrinking_window_embedding
#print axioms MultiscaleBulk.Paper.thm1_exact_two_tail_split
#print axioms MultiscaleBulk.Paper.thm1_opt_lambda_compression
#print axioms MultiscaleBulk.Paper.thm1_weight_2F1_and_L1_variance
#print axioms MultiscaleBulk.Paper.thm1_opt_lambda_poly_tail2

-- Shard 2: Spread-Clump Sharpness, Whitney-Jump Wall & Admissible Hölder
#print axioms MultiscaleBulk.Paper.thm2_spread_clump_psi_max
#print axioms MultiscaleBulk.Paper.thm2_spread_clump_extremal
#print axioms MultiscaleBulk.Paper.thm2_whitney_jump_linear_wall
#print axioms MultiscaleBulk.Paper.thm2_admissible_holder_gue_and_clump

-- Shard 3: Sub-Polynomial B₂(C₀) Collapse & Exact Contrasts
#print axioms MultiscaleBulk.Paper.thm3_b2_universal_bernoulli_transfer
#print axioms MultiscaleBulk.Paper.thm3_rh_hor_moments
#print axioms MultiscaleBulk.Paper.thm3_b2_subpoly_collapse
#print axioms MultiscaleBulk.Paper.thm3_no_b2_symmetric_clump_theta
#print axioms MultiscaleBulk.Paper.thm3_b2_spread_clump_OT_barrier

-- Shard 4: Tail-1 Obstructions & Girsanov-Saddle Decoupling
#print axioms MultiscaleBulk.Paper.thm4_near_double_psi_c
#print axioms MultiscaleBulk.Paper.thm4_surgical_pair_pinching
#print axioms MultiscaleBulk.Paper.thm4_gaussian_copula_girsanov
#print axioms MultiscaleBulk.Paper.thm4_four_coupling_separation

-- Headline raw-Mathlib showcase
#print axioms MultiscaleBulk.Headline.headline_thm1_multiscale_bulk_and_opt_lambda
#print axioms MultiscaleBulk.Headline.headline_thm2_sharpness_whitney_holder
#print axioms MultiscaleBulk.Headline.headline_thm3_b2_collapse_and_contrasts
#print axioms MultiscaleBulk.Headline.headline_thm4_tail1_obstructions
