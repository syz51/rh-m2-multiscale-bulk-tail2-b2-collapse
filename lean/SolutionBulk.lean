/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.PaperDefs
import MultiscaleBulk.Bulk.Main
import MultiscaleBulk.OptLambdaHarper.Main
import Mathlib.Tactic

/-!
# Zero-`sorry` Solution — Shard 1: Multi-Scale Bulk Closure & Optimal-`λ` Tail-2 Law (`SolutionBulk`)

Discharges every theorem of `StatementBulk.lean` directly from pure Mathlib with zero `sorry`
and zero custom axioms.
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

theorem thm1_multiscale_bulk_closure {k C₀ C₁ : ℝ} (hRH : RiemannHypothesis)
    (hk : (1 / 2 : ℝ) ≤ k) (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    (∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        M_hor_subset k T (alpha0 T) (B_L T C₀ C₁) ≤ K_Har * T * (L_T T) ^ (1 + k ^ 2) ∧
        J_neg_subset k T (B_L T C₀ C₁) ≤ C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2)) ∧
    (∃ K_1 T_1 : ℝ, 0 < K_1 ∧ 1000 ≤ T_1 ∧
      ∀ T : ℝ, T_1 ≤ T → J_neg_subset 1 T (B_L T C₀ C₁) ≤ C₀ * K_1 * T) :=
  ⟨MultiscaleBulk.OptLambdaHarper.f146_M_hor_and_J_neg_B_L_bound hRH (by linarith only [hk]) hC₀ hC₁,
   MultiscaleBulk.OptLambdaHarper.f146_J_neg_B_L_k1_O_T hRH hC₀ hC₁⟩

theorem thm1_shrinking_window_embedding {k M₀ C₀ C_H : ℝ} (hRH : RiemannHypothesis)
    (hk : (1 / 2 : ℝ) ≤ k) (hM₀ : 1 ≤ M₀) (hC₀ : 1 ≤ C₀) (hCH : 0 < C_H) :
    (∃ T₀ C_CCM : ℝ, 1000 ≤ T₀ ∧ 0 < C_CCM ∧
      ∀ {T t h : ℝ}, T₀ ≤ T → T / 2 ≤ t → t ≤ 3 * T → 0 ≤ h → h ≤ 1 →
        |(Zeta23.Ncount t (t + h) : ℝ) - (h / (2 * Real.pi)) * L_T T| ≤
          C_CCM * (L_T T / L_2 T)) ∧
    (∃ T_W C₁' : ℝ, 1000 ≤ T_W ∧ 0 < C₁' ∧
      (∀ {T C₀' : ℝ}, T_W ≤ T →
        ∀ ρ₀ ∈ zerosFinset T,
          ρ₀ ∈ B_W T M₀ C₀' (C_H / L_2 T) → ρ₀ ∈ B_L T C₀' C₁') ∧
      (∀ {k' T C₀' : ℝ}, T_W ≤ T →
        J_neg_subset k' T (B_W T M₀ C₀' (C_H / L_2 T)) ≤ J_neg_subset k' T (B_L T C₀' C₁'))) ∧
    (∃ K_W T_W0 : ℝ, 0 < K_W ∧ 1000 ≤ T_W0 ∧
      ∀ T : ℝ, T_W0 ≤ T →
        J_neg_subset k T (B_W T M₀ C₀ (C_H / L_2 T)) ≤
          C₀ ^ k * K_W * T * (L_T T) ^ ((k - 1) ^ 2)) := by
  obtain ⟨T₀, C_CCM, hT₀, hC, hccm⟩ := MultiscaleBulk.Bulk.rh_ccm_short_interval_zero_count
  obtain ⟨T_W, C₁', hTW, hC₁', hsub⟩ := MultiscaleBulk.Bulk.B_W_subset_B_L hM₀ hCH
  refine ⟨⟨T₀, C_CCM, hT₀, hC, fun hT ht1 ht2 hh0 hh1 => hccm hRH hT ht1 ht2 hh0 hh1⟩,
         ⟨T_W, C₁', hTW, hC₁', fun hT ρ₀ hρ₀ hBW => hsub hRH hT ρ₀ hρ₀ hBW,
           fun {k' T C₀'} hT => ?_⟩,
         MultiscaleBulk.OptLambdaHarper.f146_J_neg_B_W_bound hRH (by linarith only [hk]) hM₀ hC₀ hCH⟩
  unfold J_neg_subset
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_)
    (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨hmem, hBW⟩ := Finset.mem_filter.mp hρ
  exact Finset.mem_filter.mpr ⟨hmem, hsub hRH hT ρ hmem hBW⟩

theorem thm1_exact_two_tail_split (k T C₀ C₁ : ℝ) :
    J_neg_total k T =
      J_neg_subset k T (B_L T C₀ C₁) +
      J_neg_subset k T (tail1_loc T C₀) +
      J_neg_subset k T (tail2_shift T C₀ C₁) :=
  MultiscaleBulk.Bulk.exact_two_tail_split_J_neg_eq k T C₀ C₁

theorem thm1_opt_lambda_compression {C₁ : ℝ} (hC₁ : 0 < C₁) :
    lamOpt C₁ = Real.log (1 + 2 * Real.pi / C₁) ∧
    (∀ {lam : ℝ}, 0 < lam → C2Opt C₁ ≤ C2OptLam C₁ lam) ∧
    (∀ {lam : ℝ}, 0 < lam → lam ≠ lamOpt C₁ → C2Opt C₁ < C2OptLam C₁ lam) ∧
    Real.log (1 + C₁ / (2 * Real.pi)) < C2Opt C₁ ∧
    C2Opt C₁ < 1 + Real.log (1 + C₁ / (2 * Real.pi)) := by
  refine ⟨rfl,
   fun hlam => MultiscaleBulk.OptAux.c2_opt_lam_global_min hC₁ hlam,
   ?_,
   (MultiscaleBulk.OptAux.c2_opt_log_compression_bounds hC₁).1,
   (MultiscaleBulk.OptAux.c2_opt_log_compression_bounds hC₁).2⟩
  intro lam hlam hne
  set x : ℝ := C₁ / (2 * Real.pi)
  have hx : 0 < x := div_pos hC₁ (by positivity)
  set p : ℝ := Real.exp (-lam)
  have hp_pos : 0 < p := Real.exp_pos (-lam)
  have hp_lt1 : p < 1 := by
    have : -lam < 0 := by linarith
    simpa [p] using Real.exp_lt_one_iff.mpr this
  have h1mp_pos : 0 < 1 - p := by linarith
  set pstar : ℝ := x / (1 + x)
  have hpstar_pos : 0 < pstar := div_pos hx (by linarith)
  have h1mpstar : 1 - pstar = 1 / (1 + x) := by
    dsimp [pstar]; field_simp [(show 1 + x ≠ 0 by linarith)]; ring
  have h1mpstar_pos : 0 < 1 - pstar := by rw [h1mpstar]; positivity
  have hp_ne_pstar : p ≠ pstar := by
    intro hpeq
    apply hne
    have hlog1 : -lam = Real.log pstar := by
      rw [← hpeq]; exact (Real.log_exp (-lam)).symm
    have h1 : 1 + 2 * Real.pi / C₁ = (1 + x) / x := by
      dsimp [x]; field_simp [hC₁.ne', (show (2 * Real.pi : ℝ) ≠ 0 by positivity)]; ring
    have hlp : Real.log pstar = -Real.log ((1 + x) / x) := by
      have : pstar = ((1 + x) / x)⁻¹ := by
        dsimp [pstar]; field_simp [hx.ne', (show 1 + x ≠ 0 by linarith)]
      rw [this, Real.log_inv]
    unfold lamOpt
    rw [h1]
    linarith
  have hratio_ne : p / pstar ≠ 1 := by
    intro h
    exact hp_ne_pstar ((div_eq_one_iff_eq hpstar_pos.ne').mp h)
  have hC2_opt : C2Opt C₁ = -x * Real.log pstar - Real.log (1 - pstar) := by
    have hcf := MultiscaleBulk.OptAux.c2_opt_closed_form hC₁
    change C2Opt C₁ = (C₁ / (2 * Real.pi)) * Real.log (1 + 2 * Real.pi / C₁) +
      Real.log (1 + C₁ / (2 * Real.pi)) at hcf
    rw [hcf]
    have h1 : 1 + 2 * Real.pi / C₁ = (1 + x) / x := by
      dsimp [x]; field_simp [hC₁.ne', (show (2 * Real.pi : ℝ) ≠ 0 by positivity)]; ring
    have hlp : Real.log pstar = -Real.log ((1 + x) / x) := by
      have : pstar = ((1 + x) / x)⁻¹ := by
        dsimp [pstar]; field_simp [hx.ne', (show 1 + x ≠ 0 by linarith)]
      rw [this, Real.log_inv]
    have hl1mp : Real.log (1 - pstar) = -Real.log (1 + x) := by
      rw [h1mpstar, one_div, Real.log_inv]
    rw [h1, hlp, hl1mp]
    change x * Real.log ((1 + x) / x) + Real.log (1 + x) =
      -x * -Real.log ((1 + x) / x) - -Real.log (1 + x)
    ring
  have hC2_lam : C2OptLam C₁ lam = -x * Real.log p - Real.log (1 - p) := by
    unfold C2OptLam
    have hlogp : Real.log p = -lam := Real.log_exp (-lam)
    change x * lam - Real.log (1 - p) = -x * Real.log p - Real.log (1 - p)
    rw [hlogp]; ring
  rw [hC2_opt, hC2_lam]
  have hkl1 : Real.log (p / pstar) < p / pstar - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hp_pos hpstar_pos) hratio_ne
  have hkl2 : Real.log ((1 - p) / (1 - pstar)) ≤ (1 - p) / (1 - pstar) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1mp_pos h1mpstar_pos)
  have hmul1 : pstar * Real.log (p / pstar) < pstar * (p / pstar - 1) :=
    mul_lt_mul_of_pos_left hkl1 hpstar_pos
  have hmul2 : (1 - pstar) * Real.log ((1 - p) / (1 - pstar)) ≤
      (1 - pstar) * ((1 - p) / (1 - pstar) - 1) :=
    mul_le_mul_of_nonneg_left hkl2 h1mpstar_pos.le
  have hrhs1 : pstar * (p / pstar - 1) = p - pstar := by field_simp [hpstar_pos.ne']
  have hrhs2 : (1 - pstar) * ((1 - p) / (1 - pstar) - 1) = (1 - p) - (1 - pstar) := by
    field_simp [h1mpstar_pos.ne']
  have hkl : pstar * Real.log (p / pstar) + (1 - pstar) * Real.log ((1 - p) / (1 - pstar)) < 0 := by
    linarith
  have hscale : (1 + x) *
      (pstar * Real.log (p / pstar) + (1 - pstar) * Real.log ((1 - p) / (1 - pstar))) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hkl
  have hexpand : (1 + x) *
      (pstar * Real.log (p / pstar) + (1 - pstar) * Real.log ((1 - p) / (1 - pstar))) =
      x * (Real.log p - Real.log pstar) + (Real.log (1 - p) - Real.log (1 - pstar)) := by
    rw [Real.log_div hp_pos.ne' hpstar_pos.ne', Real.log_div h1mp_pos.ne' h1mpstar_pos.ne']
    have hxp : (1 + x) * pstar = x := by
      dsimp [pstar]; field_simp [(show 1 + x ≠ 0 by linarith)]
    have hx1mp : (1 + x) * (1 - pstar) = 1 := by
      rw [h1mpstar]; field_simp [(show 1 + x ≠ 0 by linarith)]
    calc (1 + x) * (pstar * (Real.log p - Real.log pstar) +
            (1 - pstar) * (Real.log (1 - p) - Real.log (1 - pstar)))
        = ((1 + x) * pstar) * (Real.log p - Real.log pstar) +
            ((1 + x) * (1 - pstar)) * (Real.log (1 - p) - Real.log (1 - pstar)) := by ring
      _ = x * (Real.log p - Real.log pstar) +
            1 * (Real.log (1 - p) - Real.log (1 - pstar)) := by rw [hxp, hx1mp]
      _ = x * (Real.log p - Real.log pstar) +
            (Real.log (1 - p) - Real.log (1 - pstar)) := by ring
  linarith

theorem thm1_weight_2F1_and_L1_variance :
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

theorem thm1_opt_lambda_poly_tail2 {k C₀ : ℝ} (hRH : RiemannHypothesis)
    (hk : (1 / 2 : ℝ) ≤ k) (hC₀ : 1 ≤ C₀) :
    ∃ A_Har : ℝ, 0 < A_Har ∧
      ∀ C₁ : ℝ, 2 ≤ C₁ →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          J_neg_subset k T (B_L T C₀ C₁) ≤
            C₀ ^ k * Real.exp (A_Har * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) *
              T * (L_T T) ^ ((k - 1) ^ 2) :=
  MultiscaleBulk.OptLambdaHarper.f153_opt_lambda_poly_tail2_bound hRH hk hC₀

end

end MultiscaleBulk.Paper
