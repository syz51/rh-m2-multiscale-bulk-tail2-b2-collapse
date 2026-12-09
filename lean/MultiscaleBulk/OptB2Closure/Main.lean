/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.GrowingCeilings

/-!
# Optimal-`λ_*` `B₂(C₀)` Closure, Peeled Shells, `B_{2q}`, and Growing Ceilings (`Main`)

Barrel module re-exporting all pure-Mathlib optimal-`λ_*` `B₂(C₀)` closure theorems:
1. All-`b ≥ 0` shift domination on `B_2`, peeled `B_2^{(r)}`, and `B_{2q}` (`ShiftDominationAndDefs`).
2. Sharp `1/4` Littlewood ceiling and extreme-regime zero-measure tail (`OptLambdaCeiling`, `OptLambdaExtremeTail`).
3. Headline RH-only closures (`HeadlineClosures`): `J_neg_B2_opt_lambda_closure`,
   `S_hor_peeled_B2r_closure`, `J_neg_one_peeled_pair_shell_le`, `J_neg_B2q_critical_closure`,
   and `J_neg_B2_gt_one_sharp_theta`.
4. Growing `C₀^*(T)` ceilings on `B_L` and `B_2` (`GrowingCeilings`).
-/
