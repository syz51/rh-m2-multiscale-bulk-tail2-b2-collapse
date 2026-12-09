/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.PaperDefs
import MultiscaleBulk.Bulk.Main
import MultiscaleBulk.OptLambdaHarper.Main
import MultiscaleBulk.ShavedHarper.Main
import Mathlib.Tactic

/-!
# Zero-`sorry` Solution — Shard 2: Multi-Scale Bulk, Shaved `(log C₁)^4` Harper & Whitney Wall (`SolutionShavedHarper`)

Discharges every Table-A theorem of `StatementShavedHarper.lean` directly from pure Mathlib with
zero `sorry` and zero custom axioms.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset Set
open MultiscaleBulk.Bulk
open MultiscaleBulk.PaperDefs
open HardGapBarrier1 (w_lambda)
open MicroWindow.SeamC (primeSet)

namespace MultiscaleBulk.Paper

noncomputable section

theorem thm2_multiscale_bulk_closure {k C₀ C₁ : ℝ} (hRH : RiemannHypothesis)
    (hk : 0 < k) (hC₀ : 2 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        M_hor_subset k T (alpha0 T) (B_L T C₀ C₁) ≤ K_Har * T * (L_T T) ^ (1 + k ^ 2) ∧
        J_neg_subset k T (B_L T C₀ C₁) ≤ C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2) :=
  MultiscaleBulk.OptLambdaHarper.f146_M_hor_and_J_neg_B_L_bound hRH hk (by linarith) hC₁

theorem thm2_shrinking_window_embedding {M₀ C_H : ℝ} (hRH : RiemannHypothesis)
    (hM₀ : 1 ≤ M₀) (hCH : 0 < C_H) :
    (∃ T_W C₁' : ℝ, 1000 ≤ T_W ∧ 0 < C₁' ∧
      (∀ {T C₀' : ℝ}, T_W ≤ T →
        ∀ ρ₀ ∈ zerosFinset T,
          ρ₀ ∈ B_W T M₀ C₀' (C_H / L_2 T) → ρ₀ ∈ B_L T C₀' C₁') ∧
      (∀ {k' T C₀' : ℝ}, T_W ≤ T →
        J_neg_subset k' T (B_W T M₀ C₀' (C_H / L_2 T)) ≤ J_neg_subset k' T (B_L T C₀' C₁'))) ∧
    (∀ {k C₀ : ℝ}, 0 < k → 2 ≤ C₀ →
      ∃ K_W T_W0 : ℝ, 0 < K_W ∧ 1000 ≤ T_W0 ∧
        ∀ T : ℝ, T_W0 ≤ T →
          J_neg_subset k T (B_W T M₀ C₀ (C_H / L_2 T)) ≤
            C₀ ^ k * K_W * T * (L_T T) ^ ((k - 1) ^ 2)) := by
  obtain ⟨T_W, C₁', hTW, hC₁', hsub⟩ := MultiscaleBulk.Bulk.B_W_subset_B_L hM₀ hCH
  refine ⟨⟨T_W, C₁', hTW, hC₁', fun hT ρ₀ hρ₀ hBW => hsub hRH hT ρ₀ hρ₀ hBW,
           fun {k' T C₀'} hT => ?_⟩,
          fun hk hC₀ => MultiscaleBulk.OptLambdaHarper.f146_J_neg_B_W_bound hRH hk hM₀ (by linarith) hCH⟩
  unfold J_neg_subset
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_)
    (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨hmem, hBW⟩ := Finset.mem_filter.mp hρ
  exact Finset.mem_filter.mpr ⟨hmem, hsub hRH hT ρ hmem hBW⟩

theorem thm2_shaved_harper_polylog4 {k C₀ : ℝ} (hRH : RiemannHypothesis)
    (hk : 1 < k) (hC₀ : 2 ≤ C₀) :
    (∃ A_sh : ℝ, 0 < A_sh ∧
      ∀ C₁ : ℝ, 2 ≤ C₁ →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          J_neg_subset k T (B_L T C₀ C₁) ≤
            C₀ ^ k * Real.exp (A_sh * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) *
              T * (L_T T) ^ ((k - 1) ^ 2)) ∧
    (∀ {δ : ℝ}, 0 < δ →
      ∃ c_cap T₀ : ℝ, 0 < c_cap ∧ 1000 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T →
          shC1Threshold ≤ shavedC1Grow k c_cap T ∧
          J_neg_subset k T (B_L T C₀ (shavedC1Grow k c_cap T)) ≤
            C₀ ^ k * (L_2 T) ^ δ * T * (L_T T) ^ ((k - 1) ^ 2)) :=
  ⟨MultiscaleBulk.ShavedHarper.shaved_harper_polylog4_bound hRH hk hC₀,
   fun hδ => MultiscaleBulk.ShavedHarper.shaved_growing_C1_polylog_ceiling hRH hk hC₀ hδ⟩

theorem thm2_whitney_jump_linear_wall {k C₀ C₁_base : ℝ} (hRH : RiemannHypothesis)
    (hk : 0 < k) (hC₀ : 2 ≤ C₀) (hC₁_base : 0 ≤ C₁_base) :
    ∃ c₀ B_crit K₀ T₀ : ℝ, 0 < c₀ ∧ 0 < B_crit ∧ 0 < K₀ ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ B_star : ℝ, B_crit ≤ B_star →
        B_star ≤ c₀ * L_T T / (L_2 T) ^ 2 →
        J_neg_subset k T (B_Whit T C₀ C₁_base B_star) ≤
          K₀ * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) * B_star ^ (-(k ^ 2)) *
            Real.exp (2 * k * (C₁_base + Real.pi) * B_star) :=
  MultiscaleBulk.OptLambdaHarper.f153_whitney_jump_linear_bound_uniform_T0 hRH hk (by linarith) hC₁_base

theorem prop_weight_2F1_and_L1_variance :
    (∀ {lam u : ℝ}, 0 < lam → 0 < u → u ≤ 1 →
      let q : ℝ := Real.exp (-lam)
      let em2 : ℝ := Real.exp (-(2 * lam * (1 - u)))
      w_lambda lam u =
        Real.exp (-(lam * u)) *
          (1 + u * ((1 - em2) / (1 - q) - 1 +
            ((1 - u) / (u + 1)) * q * hypgeom2F1_1 (u + 1) q +
            em2 * ((1 - u) / (2 - u)) * hypgeom2F1_1 (2 - u) q))) ∧
    (∀ {lam : ℝ}, 0 < lam → lam ≤ 1 / 2 →
      |I_var lam - (1 / 3 : ℝ) * (Real.log (1 / lam)) ^ 2| ≤
        19 * Real.log (1 / lam) + 255) ∧
    (∃ C_v : ℝ, 0 < C_v ∧
      ∀ {lam x : ℝ}, 0 < lam → lam ≤ 1 / 2 → 2 ≤ x → (Real.log (1 / lam)) ^ 2 ≤ Real.log x →
        ∑ p ∈ primeSet x, (w_lambda lam (Real.log (p : ℝ) / Real.log x)) ^ 2 / (p : ℝ) ≤
          Real.log (Real.log x) + I_var lam + C_v) :=
  ⟨fun hlam hu0 hu1 => MultiscaleBulk.OptLambdaHarper.w_lambda_eq_2F1 hlam hu0 hu1,
   fun hlam0 hlam1 => MultiscaleBulk.OptLambdaHarper.I_var_asymptotic hlam0 hlam1,
   MultiscaleBulk.OptLambdaHarper.prime_sum_w_lambda_sq_le_I_var_large_x⟩

end

end MultiscaleBulk.Paper
