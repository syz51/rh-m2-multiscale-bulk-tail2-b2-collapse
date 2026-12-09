/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.PaperDefs
import MultiscaleBulk.OptB2Closure.Main
import Mathlib.Tactic

/-!
# Zero-`sorry` Solution — Shard 1: Optimal-`λ_*` `B₂(C₀)` Closure, Peeled Shells & `B_{2q}` (`SolutionOptB2`)

Discharges every Table-A theorem of `StatementOptB2.lean` directly from pure Mathlib with zero
`sorry` and zero custom axioms.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset Filter Set
open MultiscaleBulk.Bulk
open MultiscaleBulk.PaperDefs

namespace MultiscaleBulk.Paper

noncomputable section

theorem thm1_opt_lambda_b2_closure (hRH : RiemannHypothesis)
    {k C₀ : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) (hC₀ : 2 ≤ C₀) :
    ∃ K_B2 T₀ : ℝ, 0 < K_B2 ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, T₀ ≤ T →
        J_neg_subset k T (B_2 T C₀) ≤ K_B2 * T * (L_T T) ^ ((k - 1) ^ 2) :=
  let ⟨K, T₀, hK, hT₀, hbd⟩ := MultiscaleBulk.OptB2Closure.J_neg_B2_opt_lambda_closure hk0 hk1 hC₀
  ⟨K, T₀, hK, hT₀, fun hT => hbd hRH hT⟩

theorem thm1_peeled_b2r_and_pair_shell (hRH : RiemannHypothesis) :
    (∀ {k C₀ : ℝ} (r : ℕ), 0 < k → k ≤ 1 → 2 ≤ C₀ →
      ∃ K_r T₀ : ℝ, 0 < K_r ∧ 1000 ≤ T₀ ∧
        ∀ {T : ℝ}, T₀ ≤ T →
          M_hor_subset k T (alpha0 T) (B_2_peeled T r C₀) ≤ K_r * T * (L_T T) ^ (1 + k ^ 2)) ∧
    (∀ {C₀ : ℝ}, 2 ≤ C₀ →
      ∃ K_pair T₀ : ℝ, 0 < K_pair ∧ 1000 ≤ T₀ ∧
        ∀ {T Δ : ℝ}, T₀ ≤ T → 0 < Δ → Δ ≤ 1 →
          J_neg_subset 1 T
            {ρ₀ ∈ B_2_peeled T 1 C₀ |
              ∀ ρ : Zeta23.zetaZeroConfig.carrier, (ρ : ℂ) ≠ ρ₀ →
                Δ ≤ |unfoldedGap T ρ₀.im (ρ : ℂ).im|} ≤
            K_pair * T * Δ ^ (-(2 : ℝ))) :=
  ⟨fun r hk0 hk1 hC₀ =>
     let ⟨K, T₀, hK, hT₀, hbd⟩ := MultiscaleBulk.OptB2Closure.S_hor_peeled_B2r_closure r hk0 hk1 hC₀
     ⟨K, T₀, hK, hT₀, fun hT => hbd hRH hT⟩,
   fun hC₀ =>
     let ⟨K, T₀, hK, hT₀, hbd⟩ := MultiscaleBulk.OptB2Closure.J_neg_one_peeled_pair_shell_le hC₀
     ⟨K, T₀, hK, hT₀, fun hT hΔ0 hΔ1 => hbd hRH hT hΔ0 hΔ1⟩⟩

theorem thm1_b2q_critical_curve (hRH : RiemannHypothesis)
    {q k C₀ : ℝ} (hqlo : 1 / 2 < q) (hqhi : q ≤ 1) (hk0 : 0 < k)
    (hkle : k ≤ q / (2 * q - 1)) (hC₀ : 2 ≤ C₀) :
    ∃ K_q T₀ : ℝ, 0 < K_q ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, T₀ ≤ T →
        J_neg_subset k T (B_2q T q C₀) ≤ K_q * T * (L_T T) ^ ((k - 1) ^ 2) :=
  let ⟨K, T₀, hK, hT₀, hbd⟩ :=
    MultiscaleBulk.OptB2Closure.J_neg_B2q_critical_closure hqlo hqhi hk0 hkle hC₀
  ⟨K, T₀, hK, hT₀, fun hT => hbd hRH hT⟩

theorem thm1_b2_sharp_theta_gt_one (hRH : RiemannHypothesis)
    {k C₀ ε : ℝ} (hk1 : 1 < k) (hC₀ : 2 ≤ C₀) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      J_neg_subset k T (B_2 T C₀) ≤ T ^ (1 + (k - 1) / 2 + ε) :=
  MultiscaleBulk.OptB2Closure.J_neg_B2_gt_one_sharp_theta hk1 hC₀ hε hRH

theorem thm1_growing_C0_ceilings (hRH : RiemannHypothesis) :
    (∀ {k C₁ : ℝ}, 0 < k → 0 ≤ C₁ →
      ∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
        ∀ {T C₀ : ℝ}, T₀ ≤ T → 2 ≤ C₀ →
          J_neg_subset k T (B_L T C₀ C₁) ≤ C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2)) ∧
    (∀ {C₀ : ℝ → ℝ},
      (∀ᶠ T : ℝ in atTop, 2 ≤ C₀ T) →
      (∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, C₀ T ≤ Real.exp (η * (L_2 T) ^ 2)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
        J_neg_subset 1 T (B_2 T (C₀ T)) ≤ T ^ (1 + ε)) :=
  ⟨fun hk hC₁ =>
     let ⟨K, T₀, hK, hT₀, hbd⟩ := MultiscaleBulk.OptB2Closure.B_L_J_neg_uniform_C0 hRH hk hC₁
     ⟨K, T₀, hK, hT₀, fun hT hC₀ => hbd hT (by linarith)⟩,
   fun h2 hub ε hε =>
     MultiscaleBulk.OptB2Closure.B_2_growing_C0_exp_o_L2sq_T_one_add_o1 hRH
       (h2.mono fun _ h => by linarith) hub ε hε⟩

end

end MultiscaleBulk.Paper
