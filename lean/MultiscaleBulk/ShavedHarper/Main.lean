/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.ShavedHarper.ShavedHarperBulk
import MultiscaleBulk.ShavedHarper.Check10RepairedAdvA
import MultiscaleBulk.ShavedHarper.ClosePairWall

/-!
# Shaved `(log C₁)^4` Harper & Sharpness Model Examples (`Main`)

Barrel module re-exporting the pure-Mathlib shaved-Harper and sharpness-example theorems:
1. Shaved unweighted-partition optimal-`λ` Harper for `k > 1` (`ShavedHarperBulk`):
   `shaved_harper_polylog4_bound` and `shaved_growing_C1_polylog_ceiling`.
2. Spread-clump sharpness & intermediate-scale tail consistency (`Check10RepairedAdvA`):
   `check10_refutes_single_scale_spread_advA`, `repaired_spread_advA_satisfies_10rh`,
   `repaired_spread_advA_decays_k_le_one`, `repaired_spread_advA_lower_and_upper_k_gt_one`,
   and `repaired_spread_advA_sharp_theta_B2_admissible`.
3. Isolated close-pair obstruction `Z_pair` & GUE `β`-repulsion Hölder gap (`ClosePairWall`):
   `close_pair_wall_10rh_and_blowup`, `beta_repulsion_pair_shell_holder_bound`,
   and `beta_repulsion_holder_critical_gap`.
-/
