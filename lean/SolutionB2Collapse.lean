/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.PaperDefs
import MultiscaleBulk.B2Collapse.Main
import MultiscaleBulk.Obstructions.Main
import Mathlib.Tactic

/-!
# Zero-`sorry` Solution — Shard 3: Sub-Polynomial `B₂(C₀)` Collapse & Exact Contrasts (`SolutionB2Collapse`)

Discharges every theorem of `StatementB2Collapse.lean` directly from pure Mathlib with zero
`sorry` and zero custom axioms.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset Set Filter
open MultiscaleBulk.Bulk
open MultiscaleBulk.PaperDefs

namespace MultiscaleBulk.Paper

noncomputable section

theorem thm3_b2_universal_bernoulli_transfer {C₀ c_δ : ℝ} (hC₀ : 1 ≤ C₀) (hcδ : 0 < c_δ) :
    (∀ {b u : ℝ}, 1 ≤ b → u ≠ 0 →
      Real.log (((1 + b) ^ 2 + u ^ 2) / (1 + u ^ 2)) ≤
        (b ^ 2 + 2 * b) * Real.log (1 + 1 / u ^ 2)) ∧
    (∃ C A₀ T₀ : ℝ, 0 < C ∧ 0 < A₀ ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        let δ₁ : ℝ := c_δ * (L_T T) ^ (-(1 / 2 : ℝ)) * (L_2 T) ^ (-(1 : ℝ))
        J_neg_subset 1 T (B_2 T C₀) ≤
          C * C₀ * (L_T T) ^ (-(2 : ℝ)) *
            Real.exp (A₀ * (L_T T / (L_2 T) ^ 2)) *
            M_hor_total 1 T δ₁) :=
  ⟨fun hb hu => MultiscaleBulk.OptAux.b2_universal_shift_kernel_bound hb hu,
   MultiscaleBulk.Bulk.J_neg_one_B2_transfer_to_M_hor_delta1 hC₀ hcδ⟩

theorem thm3_rh_hor_moments (hRH : RiemannHypothesis) :
    (∀ {k : ℝ}, 1 / 2 < k →
      ∃ c_k K_hor T₀ : ℝ, 1 ≤ c_k ∧ 0 < K_hor ∧ 1000 ≤ T₀ ∧
        ∀ {T δ : ℝ}, T₀ ≤ T →
          c_k * (L_T T) ^ (-(1 / (2 * k))) * (L_2 T) ^ (-(1 : ℝ)) ≤ δ → δ ≤ 1 / 2 →
          M_hor_total k T δ ≤ K_hor * T * L_T T * δ ^ (-(k ^ 2))) ∧
    (∀ {c : ℝ}, 0 < c →
      ∃ K_hor T₀ : ℝ, 0 < K_hor ∧ 1000 ≤ T₀ ∧
        ∀ {T δ : ℝ}, T₀ ≤ T →
          c / L_T T ≤ δ → δ ≤ 1 / 2 →
          M_hor_total (1 / 2) T δ ≤ K_hor * T * L_T T * δ ^ (-(1 / 4 : ℝ))) := by
  refine ⟨fun {_} hk => ?_, fun {_} hc => ?_⟩
  · obtain ⟨c_k, K_hor, T₀, hck, hK, hT, hM⟩ := MultiscaleBulk.B2Collapse.M_hor_total_bfh_thm13 hk
    exact ⟨c_k, K_hor, T₀, hck, hK, hT, fun hT' hlo hhi => hM hRH hT' hlo hhi⟩
  · obtain ⟨K_hor, T₀, hK, hT, hM⟩ := MultiscaleBulk.B2Collapse.M_hor_total_half_micro_window hc
    exact ⟨K_hor, T₀, hK, hT, fun hT' hlo hhi => hM hRH hT' hlo hhi⟩

theorem thm3_b2_subpoly_collapse {C₀ : ℝ} (hRH : RiemannHypothesis) (hC₀ : 1 ≤ C₀) :
    (∃ K_eff A₀ T₀ : ℝ, 0 < K_eff ∧ 0 < A₀ ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, T₀ ≤ T →
        J_neg_subset 1 T (B_2 T C₀) ≤
          K_eff * T * Real.exp (A₀ * L_T T / (L_2 T) ^ 2)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ᶠ T : ℝ in atTop, J_neg_subset 1 T (B_2 T C₀) ≤ T ^ (1 + ε)) ∧
    (∀ {k : ℝ}, 0 < k →
      (max (0 : ℝ) (2 - 1 / k - 1) = 0 ↔ k ≤ 1) ∧
      (k = 1 → max (0 : ℝ) (2 - 1 / k - 1) = 0) ∧
      (k = 3 / 2 → max (0 : ℝ) (2 - 1 / k - 1) = 1 / 3)) ∧
    (∀ {k ε : ℝ}, 1 / 2 < k → k ≤ 1 → 0 < ε →
      max (0 : ℝ) (2 - 1 / k - 1) = 0 ∧
      ∀ᶠ T : ℝ in atTop, J_neg_subset k T (B_2 T C₀) ≤ T ^ (1 + ε)) := by
  obtain ⟨K_eff, A₀, T₀, hK, hA, hT, hcol⟩ := MultiscaleBulk.B2Collapse.J_neg_one_B2_subpoly_collapse hC₀
  exact ⟨⟨K_eff, A₀, T₀, hK, hA, hT, fun hT' => hcol hRH hT'⟩,
         fun hε => MultiscaleBulk.B2Collapse.J_neg_one_B2_eventually_rpow_one_add_eps hRH hC₀ hε,
         fun hk => MultiscaleBulk.OptAux.b2_collapse_exponent_vanishes_iff hk,
         fun hk_lo hk_hi hε => MultiscaleBulk.B2Collapse.J_neg_k_B2_subpoly_of_le_one hRH hk_lo hk_hi hC₀ hε⟩

theorem thm3_no_b2_symmetric_clump_theta :
    ThetaExp 1 0 1 = 1 / 2 ∧
    (∀ r : ℕ, 1 ≤ r → ∀ δ₀ u : ℝ, 0 < δ₀ → |u| ≤ δ₀ / 2 →
      2 * Real.pi ^ 2 * (r : ℝ) ^ 2 *
        ((2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀)) ^ (4 * r) ≤
        symmetricClumpR r δ₀ u) ∧
    (∃! lam : ℝ, lam ∈ Ioo (0 : ℝ) 1 ∧ holeStatFunc lam = 0 ∧
      lam ∈ Ioo (1 / 2 : ℝ) (17 / 20) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, holeProfile x / 2 ≤ holeProfile lam / 2) ∧
      holeProfile lam / 2 = (1 / 2) * Real.log (lam ^ 2 / (1 - lam ^ 2)) ∧
      0 < holeProfile lam / 2 ∧ holeProfile lam / 2 < 1 / 2) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∀ {c ε L_T' : ℝ}, 0 < c → 1 < L_T' → c * L_T' ≤ (r : ℝ) →
      ∀ u : ℝ, |u| ≤ 1 / 2 →
        2 * ThetaExp 1 0 1 - ε -
            (2 * (Real.log (Real.sqrt 2 * Real.exp 1) - Real.log c)) / Real.log L_T' ≤
          (Real.log (symmetricClumpR r 1 u) - (1 + ε) * (2 * (r : ℝ)) * Real.log L_T') /
            ((2 * (r : ℝ)) * Real.log L_T')) := by
  refine ⟨MultiscaleBulk.CoreAux.phase_plane_exponent_theta.2.2.1,
    fun _ hr _ _ hδ hu => MultiscaleBulk.Obstructions.symmetricClumpR_ge_stirling_floor hr hδ hu,
    MultiscaleBulk.Obstructions.interior_hole_peak_c_pos,
    fun {r} hr {c ε L_T'} hc hLT hr_ge u hu => ?_⟩
  have hcl := (MultiscaleBulk.Obstructions.symmetricClump_embedded_theta_lower_bound hr zero_lt_one hc hLT
    (δ₀ := 1) (γ := 0) (by simp) hr_ge (θ_max := 1) (ε := ε) (by norm_num)).2 u hu
  have hcl' :
      2 * ThetaExp 1 0 1 - 1 * ε -
          (2 * 1 * (Real.log (Real.sqrt 2 * Real.exp 1) - Real.log c)) / Real.log L_T' ≤
        (1 * Real.log (symmetricClumpR r 1 u) -
          1 * (1 + ε) * (2 * (r : ℝ)) * Real.log L_T') /
          ((2 * (r : ℝ)) * Real.log L_T') := hcl
  simpa only [one_mul, mul_one] using hcl'

theorem thm3_b2_spread_clump_OT_barrier :
    (∀ {M : ℕ}, 0 < M → spreadClumpC1 M ≤ Real.exp 1) ∧
    (∀ {C₁ ε ΔW_max : ℝ} {M : ℕ},
      2 ≤ M → 1 < C₁ → 0 < ε → ε ≤ 1 / 4 →
      (1 / 2 : ℝ) * (C₁ / psiMaxSpread) ^ 2 ≤ (M : ℝ) →
      (M : ℝ) ≤ (C₁ / psiMaxSpread) ^ 2 →
      ΔW_max ≤ (6 / 5 : ℝ) * ((M : ℝ) * Real.log (M : ℝ)) →
      (4 * Real.log 2) * (M : ℝ) + 3 ≤ (1 / 8 : ℝ) * ((M : ℝ) * Real.log (M : ℝ)) →
      (1 / 2 : ℝ) * Real.log C₁ ≤ Real.log (M : ℝ) →
      (1 / (16 * psiMaxSpread ^ 2)) * C₁ ^ 2 * Real.log C₁ ≤
        2 * spreadClumpDeltaW0 M - (1 + ε) * ΔW_max ∧
      spreadClumpC1 M ≤ Real.exp 1) :=
  ⟨fun hM => MultiscaleBulk.Obstructions.spreadClump_C1_le_exp_one hM,
   fun hM hC₁ hε0 hε hlo hhi hWmax hbig hlog =>
     let h := MultiscaleBulk.Obstructions.spreadClump_embedded_Jminus1_lower_bound
       hM hC₁ hε0 hε hlo hhi hWmax hbig hlog
     ⟨h.1, h.2.1⟩⟩

end

end MultiscaleBulk.Paper
