/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.PaperDefs
import MultiscaleBulk.ShavedHarper.Main
import MultiscaleBulk.Obstructions.SpreadClumpExtremal
import MultiscaleBulk.Obstructions.AdmissibleHolder
import Mathlib.Tactic

/-!
# Zero-`sorry` Solution — Shard 3: Sharpness & Obstruction Examples (`SolutionWalls`)

Discharges every Table-A proposition of `StatementWalls.lean` directly from pure Mathlib with
zero `sorry` and zero custom axioms.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Real Finset Filter
open MultiscaleBulk.Bulk
open MultiscaleBulk.PaperDefs

namespace MultiscaleBulk.Paper

noncomputable section

theorem prop_spread_clump_sharpness_and_consistency :
    ((cStarSpread ^ 2 = 8 ∧ 0 < psiMaxSpread ∧
        ∀ c : ℝ, 0 < c →
          (1 / c) * ∫ t in (1 : ℝ)..2, Real.log (1 + c ^ 2 / t ^ 2) = psiSpread c ∧
          psiSpread c ≤ psiMaxSpread ∧
          (c ≠ cStarSpread → psiSpread c < psiMaxSpread)) ∧
      (∀ {M : ℕ}, 2 ≤ M →
        spreadClumpC1 M ≤ Real.exp 1 ∧
        (∀ b : ℝ, 0 < b → spreadClumpH M b / b ≤ psiMaxSpread * Real.sqrt (M : ℝ)) ∧
        (M : ℝ) * Real.log (M : ℝ) - (4 * Real.log 2) * (M : ℝ) - 3 ≤ spreadClumpDeltaW0 M)) ∧
    ((∀ {ε : ℝ}, 0 < ε → ε < 1 →
        (∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
          ((1 - ε) / 2) * ((M : ℝ) * Real.log (M : ℝ)) ≤
            2 * spreadClumpDeltaW M (Real.sqrt (M : ℝ)) - (1 + ε) * ((M : ℝ) * Real.log (M : ℝ)) ∧
          ∀ T : ℝ, ¬SpreadClumpAdmissible M ((1 + ε) * ((M : ℝ) * Real.log (M : ℝ))) T) ∧
        Tendsto (fun M : ℕ =>
          (2 * spreadClumpDeltaW M (Real.sqrt (M : ℝ)) - (1 + ε) * ((M : ℝ) * Real.log (M : ℝ))) /
            ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 (1 - ε))) ∧
      (∀ {ε : ℝ}, 0 < ε →
        (∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∀ T : ℝ, 1000 ≤ T →
          2 * (M : ℝ) ≤ L_T T / (2 * L_2 T) →
          L_2 T ≤ (2 + ε) * ((M : ℝ) * Real.log (M : ℝ)) →
          (2 + ε) * ((M : ℝ) * Real.log (M : ℝ)) ≤ L_T T →
          SpreadClumpAdmissible M ((2 + ε) * ((M : ℝ) * Real.log (M : ℝ))) T) ∧
        (∀ {k : ℝ}, 0 ≤ k → k ≤ 1 →
          (∀ M : ℕ, 20 ^ 4 ≤ M → ∀ T : ℝ, 0 ≤ T →
            spreadClumpJNeg k ε M T ≤ Real.exp (-ε * ((M : ℝ) * Real.log (M : ℝ))) * T) ∧
          ∀ T : ℝ, Tendsto (fun M : ℕ => spreadClumpJNeg k ε M T) atTop (𝓝 0)) ∧
        (∀ {k C₁ T : ℝ}, 1 < k → 2 + ε < 2 * k → c1SpreadClumpThreshold k ε ≤ C₁ → 0 ≤ T →
          0 < cSpreadClump k ε ∧
          Real.exp (cSpreadClump k ε * C₁ ^ 2 * Real.log C₁) * T ≤ spreadClumpJNegC1 k ε C₁ T ∧
          spreadClumpC1 (spreadClumpM C₁) ≤ Real.exp 1 ∧
          ∀ b : ℝ, 0 < b → spreadClumpH (spreadClumpM C₁) b / b ≤ C₁) ∧
        (∀ {k : ℝ}, 1 < k → ε < 2 →
          (∀ᶠ T : ℝ in atTop,
            SpreadClumpAdmissible (Nat.floor (L_T T / (4 * L_2 T)))
              ((2 + ε) * ((Nat.floor (L_T T / (4 * L_2 T)) : ℝ) *
                Real.log (Nat.floor (L_T T / (4 * L_2 T)) : ℝ))) T) ∧
          Tendsto (fun T : ℝ =>
            Real.log (spreadClumpJNeg k ε (Nat.floor (L_T T / (4 * L_2 T))) T / T) / L_T T)
            atTop (𝓝 (thetaB2Sharp k - ε / 4))))) :=
  ⟨⟨⟨MultiscaleBulk.OptAux.spread_advA_c_star_exact_stationarity.2.1,
     MultiscaleBulk.Obstructions.psiSpread_unique_global_max.2.2,
     fun c hc =>
       ⟨MultiscaleBulk.Obstructions.intervalIntegral_psiSpread_eq hc,
        MultiscaleBulk.Obstructions.psiSpread_unique_global_max.1 c hc,
        MultiscaleBulk.Obstructions.psiSpread_unique_global_max.2.1 c hc⟩⟩,
    fun {M} hM =>
      let hcl := MultiscaleBulk.Obstructions.spreadClump_C1_and_H_bounds (by omega : 0 < M)
      ⟨hcl.1, hcl.2, (MultiscaleBulk.Obstructions.spreadClump_deltaW0_asymptotics hM).1⟩⟩,
   ⟨fun hε0 hε1 => MultiscaleBulk.ShavedHarper.check10_refutes_single_scale_spread_advA hε0 hε1,
    fun hε0 =>
      ⟨MultiscaleBulk.ShavedHarper.repaired_spread_advA_satisfies_10rh hε0,
       fun hk0 hk1 => MultiscaleBulk.ShavedHarper.repaired_spread_advA_decays_k_le_one hk0 hk1 hε0,
       fun hk hgap hC₁ hT =>
         let h := MultiscaleBulk.ShavedHarper.repaired_spread_advA_lower_and_upper_k_gt_one hk hε0 hgap hC₁ hT
         ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩,
       fun hk hε2 =>
         MultiscaleBulk.ShavedHarper.repaired_spread_advA_sharp_theta_B2_admissible hk hε0 hε2⟩⟩⟩

theorem prop_close_pair_obstruction {a d : ℝ} (ha : 1 ≤ a) (hd_lo : a / 2 < d) (hd_hi : d ≤ a) :
    0 < cPairWall ∧
    ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ClosePairAdmissible a d T ∧
      cPairWall * T * (L_T T) ^ (2 * d - a) ≤ closePairJNeg a d T ∧
      (a = d → cPairWall * T * (closePairDelta d T)⁻¹ ≤ closePairJNeg a d T) :=
  MultiscaleBulk.ShavedHarper.close_pair_wall_10rh_and_blowup ha hd_lo hd_hi

theorem prop_beta_repulsion_gue_holder_gap :
    (∀ {ι : Type} (E : Finset ι) (w : ι → ℝ) {β d p K_p c_N T LT : ℝ},
      1 < p → (∀ i ∈ E, 0 ≤ w i) → 0 < K_p → 0 < c_N → 0 < T → 1 < LT →
      (∑ i ∈ E, (w i) ^ p ≤ K_p * T * LT ^ ((p - 1) ^ 2) * (LT ^ (-d)) ^ (-2 * p)) →
      ((E.card : ℝ) ≤ c_N * T * LT * (LT ^ (-d)) ^ β) →
      ∑ i ∈ E, w i ≤ K_p ^ (1 / p) * c_N ^ (1 - 1 / p) * T * LT ^ pairHolderNetExp p β d) ∧
    (∀ {β d : ℝ}, 2 < β → 0 < d →
      (d ≤ pairHolderDCrit β → ∀ p : ℝ, 1 < p → 0 ≤ pairHolderNetExp p β d) ∧
      (pairHolderDCrit β < d →
        1 < Real.sqrt (d * β) ∧ pairHolderNetExp (Real.sqrt (d * β)) β d < 0)) ∧
    (pairHolderDCrit 3 = 5 + 2 * Real.sqrt 6 ∧
      (9.898 : ℝ) < pairHolderDCrit 3 ∧ pairHolderDCrit 3 < (9.900 : ℝ) ∧
      (3 : ℝ) < pairHolderDCrit 3) :=
  ⟨fun {_} E w {_ _ _ _ _ _ _} hp hw hKp hcN hT hLT hmom hcard =>
     MultiscaleBulk.ShavedHarper.beta_repulsion_pair_shell_holder_bound E w hp hw hKp hcN hT hLT hmom hcard,
   fun hβ hd =>
     ⟨(MultiscaleBulk.ShavedHarper.beta_repulsion_holder_critical_gap hβ hd).1,
      (MultiscaleBulk.ShavedHarper.beta_repulsion_holder_critical_gap hβ hd).2.1⟩,
   (MultiscaleBulk.ShavedHarper.beta_repulsion_holder_critical_gap (β := 3) (d := 1) (by norm_num) zero_lt_one).2.2⟩

end

end MultiscaleBulk.Paper
