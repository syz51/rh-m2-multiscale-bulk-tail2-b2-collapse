/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.PaperDefs
import MultiscaleBulk.OptLambdaHarper.Main
import MultiscaleBulk.Obstructions.Main
import Mathlib.Tactic

/-!
# Zero-`sorry` Solution — Shard 2: Spread-Clump Sharpness, Whitney-Jump Wall & Admissible Hölder (`SolutionSharpWhitney`)

Discharges every theorem of `StatementSharpWhitney.lean` directly from pure Mathlib with zero
`sorry` and zero custom axioms.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Set Filter
open MultiscaleBulk.Bulk
open MultiscaleBulk.PaperDefs

namespace MultiscaleBulk.Paper

noncomputable section

theorem thm2_spread_clump_psi_max :
    cStarSpread ^ 2 = 8 ∧ 0 < psiMaxSpread ∧
    psiMaxSpread = 2 * (Real.arctan (1 / Real.sqrt 2) - Real.arctan (1 / (2 * Real.sqrt 2))) ∧
    ∀ c : ℝ, 0 < c →
      (1 / c) * ∫ t in (1 : ℝ)..2, Real.log (1 + c ^ 2 / t ^ 2) = psiSpread c ∧
      psiSpread c ≤ psiMaxSpread ∧
      (c ≠ cStarSpread → psiSpread c < psiMaxSpread) :=
  ⟨MultiscaleBulk.OptAux.spread_advA_c_star_exact_stationarity.2.1,
   MultiscaleBulk.Obstructions.psiSpread_unique_global_max.2.2,
   MultiscaleBulk.Obstructions.psiMaxSpread_eq,
   fun c hc => ⟨MultiscaleBulk.Obstructions.intervalIntegral_psiSpread_eq hc,
     MultiscaleBulk.Obstructions.psiSpread_unique_global_max.1 c hc,
     MultiscaleBulk.Obstructions.psiSpread_unique_global_max.2.1 c hc⟩⟩

theorem thm2_spread_clump_extremal {M : ℕ} (hM : 2 ≤ M) :
    (spreadClumpC1 M ≤ Real.exp 1 ∧
      (∀ b : ℝ, 0 < b → spreadClumpH M b / b ≤ psiMaxSpread * Real.sqrt (M : ℝ)) ∧
      (M : ℝ) * Real.log (M : ℝ) - (4 * Real.log 2) * (M : ℝ) - 3 ≤ spreadClumpDeltaW0 M) ∧
    (∀ {C₁ ε ΔW_max : ℝ} {M' : ℕ},
      2 ≤ M' → 1 < C₁ → 0 < ε → ε ≤ 1 / 4 →
      (1 / 2 : ℝ) * (C₁ / psiMaxSpread) ^ 2 ≤ (M' : ℝ) →
      (M' : ℝ) ≤ (C₁ / psiMaxSpread) ^ 2 →
      ΔW_max ≤ (6 / 5 : ℝ) * ((M' : ℝ) * Real.log (M' : ℝ)) →
      (4 * Real.log 2) * (M' : ℝ) + 3 ≤ (1 / 8 : ℝ) * ((M' : ℝ) * Real.log (M' : ℝ)) →
      (1 / 2 : ℝ) * Real.log C₁ ≤ Real.log (M' : ℝ) →
      (1 / (16 * psiMaxSpread ^ 2)) * C₁ ^ 2 * Real.log C₁ ≤
        2 * spreadClumpDeltaW0 M' - (1 + ε) * ΔW_max ∧
      spreadClumpC1 M' ≤ Real.exp 1 ∧
      ∀ b : ℝ, 0 < b → spreadClumpH M' b / b ≤ C₁) := by
  have hcl := MultiscaleBulk.Obstructions.spreadClump_C1_and_H_bounds (by omega : 0 < M)
  have hW0 := (MultiscaleBulk.Obstructions.spreadClump_deltaW0_asymptotics hM).1
  exact ⟨⟨hcl.1, hcl.2, hW0⟩,
         fun hM' hC₁ hε0 hε hlo hhi hWmax hbig hlog =>
           MultiscaleBulk.Obstructions.spreadClump_embedded_Jminus1_lower_bound
             hM' hC₁ hε0 hε hlo hhi hWmax hbig hlog⟩

theorem thm2_whitney_jump_linear_wall {k C₀ C₁_base : ℝ} (hRH : RiemannHypothesis)
    (hk : 0 < k) (hC₀ : 1 ≤ C₀) (hC₁_base : 0 ≤ C₁_base) :
    (∀ B_star : ℝ, C2OptLam C₁_base PaperDefs.lamUnit / (PaperDefs.lamUnit / (2 * Real.pi * B_star)) =
      (C₁_base + Real.pi) * B_star) ∧
    (∃ c₀ B_crit K₀ T₀ : ℝ, 0 < c₀ ∧ 0 < B_crit ∧ 0 < K₀ ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ B_star : ℝ, B_crit ≤ B_star →
        B_star ≤ c₀ * L_T T / (L_2 T) ^ 2 →
        J_neg_subset k T (B_Whit T C₀ C₁_base B_star) ≤
          K₀ * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) * B_star ^ (-(k ^ 2)) *
            Real.exp (2 * k * (C₁_base + Real.pi) * B_star)) :=
  ⟨fun B_star => MultiscaleBulk.OptLambdaHarper.C2Lin_div_beta_whit_eq C₁_base B_star,
   MultiscaleBulk.OptLambdaHarper.f153_whitney_jump_linear_bound_uniform_T0 hRH hk hC₀ hC₁_base⟩

theorem thm2_admissible_holder_gue_and_clump {C₁_base c_GUE L₂ : ℝ} (hcGUE : 0 < c_GUE) :
    (∀ {L Λ : ℝ}, 0 < L → 0 < Λ →
      0 < holderPStar L Λ ∧
      L - Λ / (holderPStar L Λ) ^ 2 = 0 ∧
      holderNetExp (holderPStar L Λ) L Λ = -(Real.sqrt Λ - Real.sqrt L) ^ 2 ∧
      (∀ p : ℝ, 0 < p → -(Real.sqrt Λ - Real.sqrt L) ^ 2 ≤ holderNetExp p L Λ) ∧
      (∀ p : ℝ, 0 < p → p ≠ holderPStar L Λ →
        -(Real.sqrt Λ - Real.sqrt L) ^ 2 < holderNetExp p L Λ)) ∧
    Tendsto (fun B : ℝ => Real.exp (holderNetExp 2 L₂ (c_GUE * B ^ 2) + 2 * (C₁_base + Real.pi) * B))
      atTop (𝓝 0) ∧
    (∀ p m C₀' Λ_m : ℝ, 1 ≤ p → 1 ≤ m → Λ_m ≤ (21 / 20 : ℝ) * (m * Real.log m) →
      (19 / 20 : ℝ) * (m * Real.log m) - C₀' * m ≤
        2 * (m * Real.log m) - C₀' * m - (1 - 1 / p) * Λ_m) := by
  refine ⟨fun {L Λ} hL hΛ => ?_,
   MultiscaleBulk.Obstructions.admissible_holder_p2_kills_gue_quadratic_tail hcGUE,
   fun _ _ _ _ hp hm hΛ =>
     MultiscaleBulk.Obstructions.admissible_holder_preserves_symmetric_m_clumps hp hm hΛ⟩
  obtain ⟨hppos, hstat, hval, hmin⟩ := MultiscaleBulk.OptAux.holder_optimal_p_star_identity hL hΛ
  refine ⟨hppos, hstat, hval, hmin, fun p hp hne => ?_⟩
  set a : ℝ := Real.sqrt L
  set b : ℝ := Real.sqrt Λ
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hL
  have ha_sq : a ^ 2 = L := Real.sq_sqrt hL.le
  have hb_sq : b ^ 2 = Λ := Real.sq_sqrt hΛ.le
  have hsub_ne : p * a - b ≠ 0 := by
    intro hzero
    apply hne
    unfold holderPStar
    rw [Real.sqrt_div hΛ.le L]
    exact (eq_div_iff ha_pos.ne').mpr (by linarith)
  have hdiff : holderNetExp p L Λ - (-(b - a) ^ 2) = (p * a - b) ^ 2 / p := by
    unfold holderNetExp
    rw [← ha_sq, ← hb_sq]
    field_simp [hp.ne']
    ring
  have hpos : 0 < (p * a - b) ^ 2 / p := div_pos (sq_pos_of_ne_zero hsub_ne) hp
  linarith

end

end MultiscaleBulk.Paper
