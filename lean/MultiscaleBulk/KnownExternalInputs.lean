/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.Bulk.Main
import MultiscaleBulk.B2Collapse.Main
import MultiscaleBulk.OptLambdaHarper.Main

/-!
# Table B — Known / Classical Prerequisites Formalized from Mathlib (`KnownExternalInputs`)

Strict Two-Table Separation: this module collects the three genuinely classical or companion-paper
prerequisites that are proved end-to-end from standard Mathlib definitions for self-contained
machine verification, while keeping them **completely excluded** from Table A (`Headline.lean`,
`Statement*.lean`, and `comparator-*.json`) so they are never counted as novel theorems:

1. **Littlewood (1924) / Carneiro–Chandee–Milinovich (2013) Short-Interval Zero Count**
   (`known_ccm_short_interval_zero_count`):
   `|N(t, t + h) - (h / (2π)) L_T| ≤ C_CCM (L_T / L_2)` for `t ∈ [T/2, 3T]`, `h ∈ [0, 1]`.
2. **Companion Paper II (`Sun2026MicroWindow`, Zenodo Concept DOI `10.5281/zenodo.24990953` /
   `PALOMAR-2026-12-09-000044`) `k = 1/2` Micro-Window Horizontal Bridge**
   (`known_companion_khalf_micro_window_bridge`):
   `M_{-1/2}^{hor}(T; δ) ≤ K_hor * T * L_T * δ^{-1/4}` for `c / L_T ≤ δ ≤ 1/2`.
3. **BFH (2026, Lem. 2.1) General-`λ` Majorant & Weighted-Partition `(log C₁)^8` Harper/BFM Base Bounds**
   (`known_harper_bfm_base_inputs`):
   general-`λ` prime-sum majorant on `B_Whit` and the weighted-partition `(log C₁)^8` optimal-`λ`
   Harper baseline (shaved to `(log C₁)^4` in Table A Theorem 1.2(2)).

Note: The optimal-`λ_*` `1/4 * L_T` ceiling on `B₂(C₀)` (`prop_b2_quarter_ceiling`, halving
Littlewood's global `1/2 * L_T` bound) and the multiplicity-weighted discrete `k > 1/2` horizontal
negative moment (`prop_discrete_hor_moment_gt_half`, discrete zero-sum counterpart to BFH 2026
Theorem 1.3's continuous `t`-integral) are our own substantive propositions and therefore live in
**Table A** (`StatementOptB2.lean` / `Headline.lean`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Set
open MultiscaleBulk.Bulk
open MultiscaleBulk.B2Collapse
open MultiscaleBulk.OptLambdaHarper
open MicroWindow.SeamC (W_delta)
open MultiscaleBulk.OptAux (C2OptLam)
open HardGapBarrier1.HadamardBFH (ccPrimeSum)

namespace MultiscaleBulk.KnownExternalInputs

noncomputable section

private lemma known_zerosIn_eq_raw (T₁ T₂ : ℝ) :
    Zeta23.zerosIn T₁ T₂ =
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂} := by
  ext ρ
  simp [Zeta23.zerosIn, Zeta23.IsNontrivialZero, and_assoc]

private lemma known_finsum_Ncount_eq_cast (T₁ T₂ : ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) =
      (Zeta23.Ncount T₁ T₂ : ℝ) := by
  rw [← known_zerosIn_eq_raw T₁ T₂,
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₁ T₂),
    Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₁ T₂),
    Nat.cast_sum]
  rfl

private lemma known_finsum_M_hor_total_eq (k T δ : ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) =
      M_hor_total k T δ := by
  rw [← known_zerosIn_eq_raw T (2 * T),
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T))]
  unfold M_hor_total M_hor_subset zerosFinset
  simp only [Set.mem_univ, Finset.filter_true]
  rfl

private lemma known_finsum_J_neg_subset_eq (k T : ℝ) (S : Set ℂ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} ∩ S,
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k))) =
      J_neg_subset k T S := by
  have hfin : ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} ∩ S).Finite := by
    rw [← known_zerosIn_eq_raw T (2 * T)]
    exact (Zeta23.zerosIn_finite T (2 * T)).inter_of_left S
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  unfold J_neg_subset
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ρ
  simp [zerosFinset, known_zerosIn_eq_raw, Set.Finite.mem_toFinset]

/-- **Table B.1 (Known; Littlewood 1924 / Carneiro–Chandee–Milinovich 2013):**
RH short-interval zero count `|N(t, t + h) - (h / (2π)) L_T| ≤ C_CCM (L_T / L_2)` stated directly
in canonical Mathlib `finsum` + `analyticOrderAt`. -/
theorem known_ccm_short_interval_zero_count :
    ∃ T₀ C_CCM : ℝ, 1000 ≤ T₀ ∧ 0 < C_CCM ∧
      ∀ (_hRH : RiemannHypothesis) {T t h : ℝ},
        T₀ ≤ T → T / 2 ≤ t → t ≤ 3 * T → 0 ≤ h → h ≤ 1 →
        let zerosI : Set ℂ :=
          {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ t < ρ.im ∧ ρ.im ≤ t + h}
        let NcountI : ℝ := ∑ᶠ ρ ∈ zerosI, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
        let L_T : ℝ := Real.log (T / (2 * Real.pi))
        let L_2 : ℝ := Real.log (Real.log T)
        |NcountI - (h / (2 * Real.pi)) * L_T| ≤ C_CCM * (L_T / L_2) := by
  obtain ⟨T₀, C_CCM, hT₀, hC, hbd⟩ := rh_ccm_short_interval_zero_count
  refine ⟨T₀, C_CCM, hT₀, hC, fun hRH {T t h} hT htlo hthi hh0 hh1 => ?_⟩
  simpa only [known_finsum_Ncount_eq_cast, MultiscaleBulk.Bulk.L_T, MultiscaleBulk.Bulk.L_2] using
    hbd hRH hT htlo hthi hh0 hh1

/-- **Table B.2 (Known External; Companion Paper II `Sun2026MicroWindow`, `k = 1/2`):**
RH discrete horizontal negative moment at `k = 1/2` across `c / L_T ≤ δ ≤ 1/2`, strictly
segregated from Table A. -/
theorem known_companion_khalf_micro_window_bridge {c : ℝ} (hc : 0 < c) :
    ∃ K_hor T₀ : ℝ, 0 < K_hor ∧ 1000 ≤ T₀ ∧
      ∀ {T δ : ℝ}, RiemannHypothesis → T₀ ≤ T →
        let L_T : ℝ := Real.log (T / (2 * Real.pi))
        let zeros : Set ℂ :=
          {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
        c / L_T ≤ δ → δ ≤ 1 / 2 →
        ∑ᶠ ρ ∈ zeros,
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
            ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(1 : ℝ)) ≤
          K_hor * T * L_T * δ ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨K_hor, T₀, hK, hT₀, hbd⟩ := M_hor_total_half_micro_window hc
  refine ⟨K_hor, T₀, hK, hT₀, fun {T δ} hRH hT hδlo hδhi => ?_⟩
  have h1 := hbd hRH hT hδlo hδhi
  rw [← known_finsum_M_hor_total_eq (1 / 2) T δ] at h1
  simpa only [show -(2 * (1 / 2 : ℝ)) = -(1 : ℝ) by norm_num, MultiscaleBulk.Bulk.L_T] using h1

/-- **Table B.3 (Known; BFH 2026 Lemma 2.1 General-`λ` Majorant & Weighted-Partition `(log C₁)^8` Harper/BFM Base):**
General-`λ` BFH Lemma 2.1 majorant on `B_Whit` and weighted-partition `(log C₁)^8` optimal-`λ` Harper
baseline (shaved to `(log C₁)^4` in Table A Theorem 1.2(2)). -/
theorem known_harper_bfm_base_inputs :
    (∃ C_M : ℝ, 0 < C_M ∧
      ∀ {T C₀' C₁_base B_star lam β : ℝ} {ρ₀ : ℂ}, RiemannHypothesis →
        1000 ≤ T → 1 ≤ C₀' → 0 ≤ C₁_base → 1 ≤ B_star →
        ρ₀ ∈ B_Whit T C₀' C₁_base B_star → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
        0 < lam → 0 < β → β ≤ 1 → 2 ≤ T ^ β →
        B_star ≤ lam / (2 * Real.pi * β) → lam / (2 * Real.pi * β) ≤ b_max T →
        (1 + lam / (2 * Real.pi * β)) * alpha0 T ≤ 3 / 2 →
        let b : ℝ := lam / (2 * Real.pi * β)
        let δ₁ : ℝ := (1 + b) * alpha0 T
        W_delta (alpha0 T) ρ₀.im ≤
          -ccPrimeSum (T ^ β) (δ₁ * Real.log (T ^ β)) ρ₀.im +
            C2OptLam C₁_base lam / β + C_M) ∧
    (∀ {k C₀ : ℝ}, RiemannHypothesis → (1 / 2 : ℝ) ≤ k → 1 ≤ C₀ →
      ∃ A_Har : ℝ, 0 < A_Har ∧
        ∀ C₁ : ℝ, 2 ≤ C₁ →
          ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
            let zeros : Set ℂ :=
              {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
            let L_T : ℝ := Real.log (T / (2 * Real.pi))
            ∑ᶠ ρ ∈ zeros ∩ B_L T C₀ C₁,
              ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
              C₀ ^ k * Real.exp (A_Har * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) *
                T * L_T ^ ((k - 1) ^ 2)) := by
  refine ⟨bfh_general_lambda_on_B_Whit, fun hRH hk hC₀ => ?_⟩
  obtain ⟨A_Har, hA, hall⟩ := f153_opt_lambda_poly_tail2_bound hRH hk hC₀
  refine ⟨A_Har, hA, fun C₁ hC₁ => ?_⟩
  obtain ⟨T₀, hT₀, hbd⟩ := hall C₁ hC₁
  refine ⟨T₀, hT₀, fun T hT => ?_⟩
  simpa only [known_finsum_J_neg_subset_eq, MultiscaleBulk.Bulk.L_T] using hbd T hT

end

end MultiscaleBulk.KnownExternalInputs
