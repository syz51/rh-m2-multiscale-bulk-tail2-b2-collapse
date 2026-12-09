/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import SolutionOptB2
import SolutionShavedHarper
import SolutionWalls
import SolutionObstructions

/-!
# Five-Minute Referee Showcase — Table A Flagship Theorems (`Headline.lean`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) Table-A flagship theorems for
the companion manuscript, strictly segregated from formalized classical/external prerequisites
(which live in `MultiscaleBulk/KnownExternalInputs.lean` and Table B of `lean/INDEX.md`).

## Modeling Conventions

Every nontrivial-zero sum on the user-facing statement surface below is stated directly in
canonical Mathlib primitives with **zero** `Zeta23` or `MultiscaleBulk` zero-sum wrappers:
- Dyadic zero set in `(T, 2 T]`:
  `zeros := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}`.
- Multiplicity-weighted discrete negative moment over a bulk subset `S : Set ℂ`:
  `∑ᶠ ρ ∈ zeros ∩ S, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k))`.
- Multiplicity-weighted horizontal shifted negative moment at `δ₀ = 2π / log(T / (2π))`:
  `∑ᶠ ρ ∈ zeros ∩ S, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖riemannZeta (((1 / 2 + δ₀ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))`.
- Dyadic zero count: `Ncount := ∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)`.

All bridges between these canonical `finsum` + `analyticOrderAt` expressions and internal helpers
are kept strictly `private` below.

## Table-A Flagship Exports
1. **`headline_thm1_opt_lambda_b2_closure` (Theorem 1.1):** Optimal-`λ_*` `B₂(C₀)` closure for all
   `k ∈ (0, 1]` (with `J_{-1}^{B₂} ≪_{C₀} T`, eliminating Tail 2 at `k ≤ 1`), peeled bulk
   `B₂^{(r)}(C₀)` horizontal and dyadic pair-shell closure (`J_{-1} ≪ T Δ^{-2}`), `B_{2q}(C₀)`
   critical curve `k ≤ q / (2q - 1)`, sharp phase-plane exponent `Θ_{B₂}(k) = max(0, (k - 1)/2)`
   for `k > 1`, and growing `C₀^*(T)` ceilings on `B_L` and `B_2`.
2. **`headline_thm2_shaved_harper_and_whitney` (Theorem 1.2):** Multi-scale bulk `B_L(C₀, C₁)` and
   shrinking local-density window `B_W(M₀, C₀, C_H / L_2)` all-`k > 0` closures, shaved
   `(log C₁)^4` unweighted-partition optimal-`λ` Harper for `k > 1` with growing-`C₁(T)` ceiling
   `L_4^{-2/k}`, and `T₀`-uniform stopped Harper linear Whitney-Jump wall on `B_Whit`.
3. **`headline_thm3_check10_advA_and_pair_wall` (Theorem 1.3):** Spread-clump extremal (`c_* = 2√2`),
   Check `#10` refutation of `p = e^{-(1 + ε) M log M}` at `b_* = √M`, repaired `10/10`-RH Spread
   `Adv A` (`p = e^{-(2 + ε) M log M}`, matching `k > 1` `C₁² log C₁` and sharp `Θ_{B₂}(k) = (k - 1)/2`),
   `10/10`-RH Close-Pair Wall `Z_pair` (`J_{-1} ≫ T L_T^{2d - a}`), and GUE `β = 3` Hölder gap
   `5 + 2√6 ∈ (9.898, 9.900) > 3`.
4. **`headline_thm4_tail1_coupling_obstructions` (Theorem 1.4):** Exact `MeasureTheory`
   Gaussian-copula conditional-shift / Radon–Nikodym exponential tilt law (`r_c^{GC}(β) = 0`) and
   exact saddle-decoupled `b_*(β) = (1 + √(2/β))⁻¹` phase transition.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter MeasureTheory Set
open MultiscaleBulk.Bulk
open MultiscaleBulk.PaperDefs
open MultiscaleBulk.Paper

namespace MultiscaleBulk.Headline

noncomputable section

/-! ## Private Canonical-Mathlib `finsum` + `analyticOrderAt` Bridges -/

private lemma zerosIn_eq_raw (T₁ T₂ : ℝ) :
    Zeta23.zerosIn T₁ T₂ =
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂} := by
  ext ρ
  simp [Zeta23.zerosIn, Zeta23.IsNontrivialZero, and_assoc]

private lemma finsum_Ncount_eq_cast (T₁ T₂ : ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) =
      (Zeta23.Ncount T₁ T₂ : ℝ) := by
  rw [← zerosIn_eq_raw T₁ T₂,
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₁ T₂),
    Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₁ T₂),
    Nat.cast_sum]
  rfl

private lemma finsum_filter_zeros_eq_toFinset_sum (T : ℝ) (S : Set ℂ) (f : ℂ → ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} ∩ S,
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * f ρ) =
      ∑ ρ ∈ (zerosFinset T).filter (fun ρ => ρ ∈ S), (Zeta23.zeroMult ρ : ℝ) * f ρ := by
  have hfin : ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} ∩ S).Finite := by
    rw [← zerosIn_eq_raw T (2 * T)]
    exact (Zeta23.zerosIn_finite T (2 * T)).inter_of_left S
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ρ
  simp [zerosFinset, zerosIn_eq_raw, Set.Finite.mem_toFinset]

private lemma finsum_J_neg_subset_eq (k T : ℝ) (S : Set ℂ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} ∩ S,
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k))) =
      J_neg_subset k T S :=
  finsum_filter_zeros_eq_toFinset_sum T S (fun ρ => ‖deriv riemannZeta ρ‖ ^ (-(2 * k)))

private lemma finsum_M_hor_subset_eq (k T δ : ℝ) (S : Set ℂ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} ∩ S,
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) =
      M_hor_subset k T δ S :=
  finsum_filter_zeros_eq_toFinset_sum T S
    (fun ρ => ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)))

private lemma peeled_pair_shell_set_eq (T C₀ Δ : ℝ) :
    {ρ₀ ∈ B_2_peeled T 1 C₀ |
      ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ ≠ ρ₀ →
        Δ ≤ |(ρ₀.im - ρ.im) * Real.log (T / (2 * Real.pi)) / (2 * Real.pi)|} =
    {ρ₀ ∈ B_2_peeled T 1 C₀ |
      ∀ ρ : Zeta23.zetaZeroConfig.carrier, (ρ : ℂ) ≠ ρ₀ →
        Δ ≤ |unfoldedGap T ρ₀.im (ρ : ℂ).im|} := by
  ext ρ₀
  constructor
  · rintro ⟨hB, hgap⟩
    refine ⟨hB, fun ρ hne => ?_⟩
    obtain ⟨hz, hre0, hre1⟩ := ρ.2
    exact hgap (ρ : ℂ) hz hre0 hre1 hne
  · rintro ⟨hB, hgap⟩
    refine ⟨hB, fun ρ hz hre0 hre1 hne => ?_⟩
    exact hgap ⟨ρ, hz, hre0, hre1⟩ hne

/-! ## Theorem 1.1 — Optimal-`λ_*` `B₂(C₀)` Closure, Peeled Shells, `B_{2q}` & Growing `C₀^*(T)` -/

theorem headline_thm1_opt_lambda_b2_closure (hRH : RiemannHypothesis) :
    -- (1) Optimal-λ_* B₂(C₀) closure for all k ∈ (0, 1] (at k = 1: O_{C₀}(T), eliminating Tail 2)
    (∀ {k C₀ : ℝ}, 0 < k → k ≤ 1 → 2 ≤ C₀ →
      ∃ K_B2 T₀ : ℝ, 0 < K_B2 ∧ 1000 ≤ T₀ ∧
        ∀ {T : ℝ}, T₀ ≤ T →
          let zeros : Set ℂ :=
            {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
          let L_T : ℝ := Real.log (T / (2 * Real.pi))
          ∑ᶠ ρ ∈ zeros ∩ B_2 T C₀,
            ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
            K_B2 * T * L_T ^ ((k - 1) ^ 2)) ∧
    -- (2) Peeled bulk B₂^{(r)}(C₀) horizontal closure & dyadic pair-shell J_{-1} ≪ T Δ^{-2}
    ((∀ {k C₀ : ℝ} (r : ℕ), 0 < k → k ≤ 1 → 2 ≤ C₀ →
        ∃ K_r T₀ : ℝ, 0 < K_r ∧ 1000 ≤ T₀ ∧
          ∀ {T : ℝ}, T₀ ≤ T →
            let zeros : Set ℂ :=
              {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
            let L_T : ℝ := Real.log (T / (2 * Real.pi))
            let δ₀ : ℝ := 2 * Real.pi / L_T
            ∑ᶠ ρ ∈ zeros ∩ B_2_peeled T r C₀,
              ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
                ‖riemannZeta (((1 / 2 + δ₀ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
              K_r * T * L_T ^ (1 + k ^ 2)) ∧
      (∀ {C₀ : ℝ}, 2 ≤ C₀ →
        ∃ K_pair T₀ : ℝ, 0 < K_pair ∧ 1000 ≤ T₀ ∧
          ∀ {T Δ : ℝ}, T₀ ≤ T → 0 < Δ → Δ ≤ 1 →
            let zeros : Set ℂ :=
              {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
            let S_Δ : Set ℂ :=
              {ρ₀ ∈ B_2_peeled T 1 C₀ |
                ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ ≠ ρ₀ →
                  Δ ≤ |(ρ₀.im - ρ.im) * Real.log (T / (2 * Real.pi)) / (2 * Real.pi)|}
            ∑ᶠ ρ ∈ zeros ∩ S_Δ,
              ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 : ℝ)) ≤
              K_pair * T * Δ ^ (-(2 : ℝ)))) ∧
    -- (3) General B_{2q}(C₀) critical curve q ∈ (1/2, 1], 0 < k ≤ q / (2q - 1)
    (∀ {q k C₀ : ℝ}, 1 / 2 < q → q ≤ 1 → 0 < k → k ≤ q / (2 * q - 1) → 2 ≤ C₀ →
      ∃ K_q T₀ : ℝ, 0 < K_q ∧ 1000 ≤ T₀ ∧
        ∀ {T : ℝ}, T₀ ≤ T →
          let zeros : Set ℂ :=
            {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
          let L_T : ℝ := Real.log (T / (2 * Real.pi))
          ∑ᶠ ρ ∈ zeros ∩ B_2q T q C₀,
            ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
            K_q * T * L_T ^ ((k - 1) ^ 2)) ∧
    -- (4) Sharp k > 1 phase-plane exponent Θ_{B₂}(k) = max(0, (k - 1)/2)
    (∀ {k C₀ ε : ℝ}, 1 < k → 2 ≤ C₀ → 0 < ε →
      ∀ᶠ T : ℝ in atTop,
        let zeros : Set ℂ :=
          {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
        ∑ᶠ ρ ∈ zeros ∩ B_2 T C₀,
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
          T ^ (1 + (k - 1) / 2 + ε)) ∧
    -- (5) Growing C₀^*(T) ceilings on B_L (C₀-uniform for C₀ ≥ 2) and B₂ (exp(o(L₂²)) ⟹ T^{1+ε})
    ((∀ {k C₁ : ℝ}, 0 < k → 0 ≤ C₁ →
        ∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
          ∀ {T C₀ : ℝ}, T₀ ≤ T → 2 ≤ C₀ →
            let zeros : Set ℂ :=
              {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
            let L_T : ℝ := Real.log (T / (2 * Real.pi))
            ∑ᶠ ρ ∈ zeros ∩ B_L T C₀ C₁,
              ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
              C₀ ^ k * K_Har * T * L_T ^ ((k - 1) ^ 2)) ∧
      (∀ {C₀ : ℝ → ℝ},
        (∀ᶠ T : ℝ in atTop, 2 ≤ C₀ T) →
        (∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, C₀ T ≤ Real.exp (η * (Real.log (Real.log T)) ^ 2)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
          let zeros : Set ℂ :=
            {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
          ∑ᶠ ρ ∈ zeros ∩ B_2 T (C₀ T),
            ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 : ℝ)) ≤
            T ^ (1 + ε))) := by
  have h2 := thm1_peeled_b2r_and_pair_shell hRH
  have h5 := thm1_growing_C0_ceilings hRH
  refine ⟨fun hk0 hk1 hC₀ => ?_,
    ⟨fun r hk0 hk1 hC₀ => ?_, fun hC₀ => ?_⟩,
    fun hqlo hqhi hk0 hkle hC₀ => ?_,
    fun hk1 hC₀ hε => ?_,
    ⟨fun hk hC₁ => ?_, fun hlo hub ε hε => ?_⟩⟩
  · obtain ⟨K, T₀, hK, hT₀, hbd⟩ := thm1_opt_lambda_b2_closure hRH hk0 hk1 hC₀
    refine ⟨K, T₀, hK, hT₀, fun {T} hT => ?_⟩
    simpa only [finsum_J_neg_subset_eq, MultiscaleBulk.Bulk.L_T] using hbd hT
  · obtain ⟨K, T₀, hK, hT₀, hbd⟩ := h2.1 r hk0 hk1 hC₀
    refine ⟨K, T₀, hK, hT₀, fun {T} hT => ?_⟩
    simpa only [finsum_M_hor_subset_eq, MultiscaleBulk.Bulk.alpha0, MultiscaleBulk.Bulk.L_T] using hbd hT
  · obtain ⟨K, T₀, hK, hT₀, hbd⟩ := h2.2 hC₀
    refine ⟨K, T₀, hK, hT₀, fun {T Δ} hT hΔ0 hΔ1 => ?_⟩
    have h := hbd hT hΔ0 hΔ1
    rw [← peeled_pair_shell_set_eq T _ Δ, ← finsum_J_neg_subset_eq 1 T] at h
    simpa only [mul_one] using h
  · obtain ⟨K, T₀, hK, hT₀, hbd⟩ := thm1_b2q_critical_curve hRH hqlo hqhi hk0 hkle hC₀
    refine ⟨K, T₀, hK, hT₀, fun {T} hT => ?_⟩
    simpa only [finsum_J_neg_subset_eq, MultiscaleBulk.Bulk.L_T] using hbd hT
  · filter_upwards [thm1_b2_sharp_theta_gt_one hRH hk1 hC₀ hε] with T hT
    simpa only [finsum_J_neg_subset_eq] using hT
  · obtain ⟨K, T₀, hK, hT₀, hbd⟩ := h5.1 hk hC₁
    refine ⟨K, T₀, hK, hT₀, fun {T C₀} hT hC₀ => ?_⟩
    simpa only [finsum_J_neg_subset_eq, MultiscaleBulk.Bulk.L_T] using hbd hT hC₀
  · filter_upwards [h5.2 hlo hub ε hε] with T hT
    rw [← finsum_J_neg_subset_eq 1 T] at hT
    simpa only [mul_one] using hT

/-! ## Theorem 1.2 — Multi-Scale Bulk `B_L`/`B_W`, Shaved `(log C₁)^4` Harper & Whitney Wall -/

theorem headline_thm2_shaved_harper_and_whitney (hRH : RiemannHypothesis) :
    -- (1) Multi-scale bulk B_L(C₀, C₁) & shrinking local-density window B_W(M₀, C₀, C_H / L_2) all-k closures
    --     plus (T, 2T] ∩ B_W(M₀, C₀', C_H / L_2) ⊆ B_L(C₀', C₁') with (T_W, C₁') depending only on (M₀, C_H)
    ((∀ {k C₀ C₁ : ℝ}, 0 < k → 2 ≤ C₀ → 0 ≤ C₁ →
        ∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
          ∀ T : ℝ, T₀ ≤ T →
            let zeros : Set ℂ :=
              {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
            let L_T : ℝ := Real.log (T / (2 * Real.pi))
            let δ₀ : ℝ := 2 * Real.pi / L_T
            (∑ᶠ ρ ∈ zeros ∩ B_L T C₀ C₁,
              ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
                ‖riemannZeta (((1 / 2 + δ₀ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
              K_Har * T * L_T ^ (1 + k ^ 2)) ∧
            (∑ᶠ ρ ∈ zeros ∩ B_L T C₀ C₁,
              ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
              C₀ ^ k * K_Har * T * L_T ^ ((k - 1) ^ 2))) ∧
      (∀ {M₀ C_H : ℝ}, 1 ≤ M₀ → 0 < C_H →
        (∃ T_W C₁' : ℝ, 1000 ≤ T_W ∧ 0 < C₁' ∧
          ∀ {T C₀' : ℝ}, T_W ≤ T →
            let zeros : Set ℂ :=
              {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
            let L_2 : ℝ := Real.log (Real.log T)
            ∀ ρ₀ ∈ zeros, ρ₀ ∈ B_W T M₀ C₀' (C_H / L_2) → ρ₀ ∈ B_L T C₀' C₁') ∧
        (∀ {k C₀ : ℝ}, 0 < k → 2 ≤ C₀ →
          ∃ K_W T_W0 : ℝ, 0 < K_W ∧ 1000 ≤ T_W0 ∧
            ∀ T : ℝ, T_W0 ≤ T →
              let zeros : Set ℂ :=
                {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
              let L_T : ℝ := Real.log (T / (2 * Real.pi))
              let L_2 : ℝ := Real.log (Real.log T)
              ∑ᶠ ρ ∈ zeros ∩ B_W T M₀ C₀ (C_H / L_2),
                ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
                C₀ ^ k * K_W * T * L_T ^ ((k - 1) ^ 2)))) ∧
    -- (2) Shaved (log C₁)^4 unweighted-partition optimal-λ Harper for k > 1 & growing-C₁ ceiling
    ((∀ {k C₀ : ℝ}, 1 < k → 2 ≤ C₀ →
        ∃ A_sh : ℝ, 0 < A_sh ∧
          ∀ C₁ : ℝ, 2 ≤ C₁ →
            ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
              let zeros : Set ℂ :=
                {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
              let L_T : ℝ := Real.log (T / (2 * Real.pi))
              ∑ᶠ ρ ∈ zeros ∩ B_L T C₀ C₁,
                ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
                C₀ ^ k * Real.exp (A_sh * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) *
                  T * L_T ^ ((k - 1) ^ 2)) ∧
      (∀ {k C₀ δ : ℝ}, 1 < k → 2 ≤ C₀ → 0 < δ →
        ∃ c_cap T₀ : ℝ, 0 < c_cap ∧ 1000 ≤ T₀ ∧
          ∀ T : ℝ, T₀ ≤ T →
            let zeros : Set ℂ :=
              {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
            let L_T : ℝ := Real.log (T / (2 * Real.pi))
            let L_2 : ℝ := Real.log (Real.log T)
            shC1Threshold ≤ shavedC1Grow k c_cap T ∧
            ∑ᶠ ρ ∈ zeros ∩ B_L T C₀ (shavedC1Grow k c_cap T),
              ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
              C₀ ^ k * L_2 ^ δ * T * L_T ^ ((k - 1) ^ 2))) ∧
    -- (3) T₀-uniform stopped Harper linear Whitney-Jump wall on B_Whit
    (∀ {k C₀ C₁_base : ℝ}, 0 < k → 2 ≤ C₀ → 0 ≤ C₁_base →
      ∃ c₀ B_crit K₀ T₀ : ℝ, 0 < c₀ ∧ 0 < B_crit ∧ 0 < K₀ ∧ 1000 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → ∀ B_star : ℝ, B_crit ≤ B_star →
          let zeros : Set ℂ :=
            {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
          let L_T : ℝ := Real.log (T / (2 * Real.pi))
          let L_2 : ℝ := Real.log (Real.log T)
          B_star ≤ c₀ * L_T / L_2 ^ 2 →
          ∑ᶠ ρ ∈ zeros ∩ B_Whit T C₀ C₁_base B_star,
            ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
            K₀ * C₀ ^ k * T * L_T ^ ((k - 1) ^ 2) * B_star ^ (-(k ^ 2)) *
              Real.exp (2 * k * (C₁_base + Real.pi) * B_star)) := by
  refine ⟨⟨fun hk hC₀ hC₁ => ?_, fun hM₀ hCH => ?_⟩,
    ⟨fun hk hC₀ => ?_, fun hk hC₀ hδ => ?_⟩,
    fun hk hC₀ hC₁_base => ?_⟩
  · obtain ⟨K_Har, T₀, hK, hT₀, hBL⟩ := thm2_multiscale_bulk_closure hRH hk hC₀ hC₁
    refine ⟨K_Har, T₀, hK, hT₀, fun T hT => ?_⟩
    simpa only [finsum_M_hor_subset_eq, finsum_J_neg_subset_eq, MultiscaleBulk.Bulk.alpha0,
      MultiscaleBulk.Bulk.L_T] using hBL T hT
  · obtain ⟨⟨T_W, C₁', hTW, hC₁', hsub, _⟩, hBW_all⟩ := thm2_shrinking_window_embedding hRH hM₀ hCH
    refine ⟨⟨T_W, C₁', hTW, hC₁', fun {T C₀'} hT ρ₀ hρ₀ hBW => ?_⟩, fun hk hC₀ => ?_⟩
    · have hmem : ρ₀ ∈ zerosFinset T := by
        simp only [zerosFinset, Set.Finite.mem_toFinset, zerosIn_eq_raw]
        exact hρ₀
      exact hsub hT ρ₀ hmem hBW
    · obtain ⟨K_W, T_W0, hKW, hTW0, hBW⟩ := hBW_all hk hC₀
      refine ⟨K_W, T_W0, hKW, hTW0, fun T hT => ?_⟩
      simpa only [finsum_J_neg_subset_eq, MultiscaleBulk.Bulk.L_T, MultiscaleBulk.Bulk.L_2] using hBW T hT
  · obtain ⟨A_sh, hAsh, hsh⟩ := (thm2_shaved_harper_polylog4 hRH hk hC₀).1
    refine ⟨A_sh, hAsh, fun C₁ hC₁ => ?_⟩
    obtain ⟨T₀, hT₀, hbd⟩ := hsh C₁ hC₁
    refine ⟨T₀, hT₀, fun T hT => ?_⟩
    simpa only [finsum_J_neg_subset_eq, MultiscaleBulk.Bulk.L_T] using hbd T hT
  · obtain ⟨c_cap, T₀, hc, hT₀, hbd⟩ := (thm2_shaved_harper_polylog4 hRH hk hC₀).2 hδ
    refine ⟨c_cap, T₀, hc, hT₀, fun T hT => ?_⟩
    simpa only [finsum_J_neg_subset_eq, MultiscaleBulk.Bulk.L_T, MultiscaleBulk.Bulk.L_2] using hbd T hT
  · obtain ⟨c₀, B_crit, K₀, T₀, hc₀, hBc, hK₀, hT₀, hbd⟩ :=
      thm2_whitney_jump_linear_wall hRH hk hC₀ hC₁_base
    refine ⟨c₀, B_crit, K₀, T₀, hc₀, hBc, hK₀, hT₀, fun T hT B_star hB hBhi => ?_⟩
    simpa only [finsum_J_neg_subset_eq, MultiscaleBulk.Bulk.L_T] using hbd T hT B_star hB hBhi

/-! ## Theorem 1.3 — Check `#10` / Repaired `Adv A`, Close-Pair Wall `Z_pair` & GUE Hölder Gap -/

theorem headline_thm3_check10_advA_and_pair_wall :
    -- (1) Spread-clump extremal, Check #10 refutation & repaired 10/10-RH Spread Adv A
    (((cStarSpread ^ 2 = 8 ∧ 0 < psiMaxSpread ∧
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
            ∀ T : ℝ, ¬SpreadAdvA10RH M ((1 + ε) * ((M : ℝ) * Real.log (M : ℝ))) T) ∧
          Tendsto (fun M : ℕ =>
            (2 * spreadClumpDeltaW M (Real.sqrt (M : ℝ)) - (1 + ε) * ((M : ℝ) * Real.log (M : ℝ))) /
              ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 (1 - ε))) ∧
        (∀ {ε : ℝ}, 0 < ε →
          (∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∀ T : ℝ, 1000 ≤ T →
            2 * (M : ℝ) ≤ L_T T / (2 * L_2 T) →
            L_2 T ≤ (2 + ε) * ((M : ℝ) * Real.log (M : ℝ)) →
            (2 + ε) * ((M : ℝ) * Real.log (M : ℝ)) ≤ L_T T →
            SpreadAdvA10RH M ((2 + ε) * ((M : ℝ) * Real.log (M : ℝ))) T) ∧
          (∀ {k : ℝ}, 0 ≤ k → k ≤ 1 →
            (∀ M : ℕ, 20 ^ 4 ≤ M → ∀ T : ℝ, 0 ≤ T →
              repairedAdvAJNeg k ε M T ≤ Real.exp (-ε * ((M : ℝ) * Real.log (M : ℝ))) * T) ∧
            ∀ T : ℝ, Tendsto (fun M : ℕ => repairedAdvAJNeg k ε M T) atTop (𝓝 0)) ∧
          (∀ {k C₁ T : ℝ}, 1 < k → 2 + ε < 2 * k → c1RepairedThreshold k ε ≤ C₁ → 0 ≤ T →
            0 < cAdvRepaired k ε ∧
            Real.exp (cAdvRepaired k ε * C₁ ^ 2 * Real.log C₁) * T ≤ repairedAdvAJNegC1 k ε C₁ T ∧
            repairedAdvAJNegC1 k ε C₁ T ≤
              Real.exp (cAdvRepairedUpperCoeff k * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) * T ∧
            spreadClumpC1 (repairedAdvAM C₁) ≤ Real.exp 1 ∧
            ∀ b : ℝ, 0 < b → spreadClumpH (repairedAdvAM C₁) b / b ≤ C₁) ∧
          (∀ {k : ℝ}, 1 < k →
            (∀ T : ℝ, 100 ≤ T →
              2 * (Nat.floor (L_T T / (4 * L_2 T)) : ℝ) ≤ L_T T / (2 * L_2 T)) ∧
            Tendsto (fun T : ℝ =>
              Real.log (repairedAdvAJNeg k ε (Nat.floor (L_T T / (4 * L_2 T))) T / T) / L_T T)
              atTop (𝓝 (thetaB2Sharp k - ε / 4)))))) ∧
    -- (2) 10/10-RH Close-Pair Wall Z_pair & β-repulsion / GUE β = 3 Hölder gap 5 + 2√6 > 3
    ((∀ {a d : ℝ}, 1 ≤ a → a / 2 < d → d ≤ a →
        0 < cPairWall ∧
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          ClosePair10RH a d T ∧
          cPairWall * T * (L_T T) ^ (2 * d - a) ≤ closePairJNeg a d T ∧
          (a = d → cPairWall * T * (closePairDelta d T)⁻¹ ≤ closePairJNeg a d T)) ∧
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
        (3 : ℝ) < pairHolderDCrit 3)) :=
  ⟨thm3_check10_refutation_and_repaired_advA,
   ⟨fun ha hd_lo hd_hi => thm3_close_pair_wall_10rh ha hd_lo hd_hi,
    thm3_beta_repulsion_gue_holder_gap.1,
    thm3_beta_repulsion_gue_holder_gap.2.1,
    thm3_beta_repulsion_gue_holder_gap.2.2⟩⟩

/-! ## Theorem 1.4 — Substantive Tail-1 Coupling Obstructions -/

theorem headline_thm4_tail1_coupling_obstructions :
    -- (1) Exact Gaussian-copula conditional-shift / Radon–Nikodym exponential tilt & r_c^{GC}(β) = 0
    (∀ {β k L_2 ρ : ℝ}, 2 < β → 0 < k → 2 * k < β → 0 ≤ L_2 → |ρ| ≤ 1 →
      (∫ p, Real.exp (2 * k * (G_gc L_2 ρ p + E_gc β p)) ∂(stdGauss.prod stdGauss)) /
        (∫ p, Real.exp (2 * k * G_gc L_2 ρ p) ∂(stdGauss.prod stdGauss)) =
        condShiftF k β (ρ * Real.sqrt L_2) ∧
      Tendsto (fun lam => Real.log (condShiftF k β lam) / lam ^ 2)
        atTop (𝓝 (2 * k ^ 3 / (β - 2 * k))) ∧
      (∀ lam : ℕ → ℝ, (∀ n, 0 ≤ lam n) →
        ((∃ M : ℝ, ∀ n, condShiftF k β (lam n) ≤ M) ↔ (∃ C : ℝ, ∀ n, lam n ≤ C)))) ∧
    -- (2) Saddle-decoupled b_*(β) phase transition
    (∀ {β : ℝ}, 2 < β →
      (∀ b : ℝ, 0 ≤ b → b < bStar β →
        Tendsto (fun L => saddleDecoupledBulk β b L) atTop (𝓝 0)) ∧
      (∀ b : ℝ, bStar β < b → b < 1 →
        Tendsto (fun L => saddleDecoupledBulk β b L) atTop atTop)) :=
  ⟨fun hβ2 hk hβ2k hL2 hρ => thm4_gaussian_copula_conditional_shift hβ2 hk hβ2k hL2 hρ,
   fun hβ => thm4_saddle_decoupled_transition hβ⟩

end

/-! ## Concrete Non-Vacuity Witness (Zero Discarded Conclusions) -/

/-- Concrete non-vacuity witness simultaneously instantiating all four Table-A flagship theorems
at the rich bulk threshold `C₀ = 200` (matching Remark 4.4's empirical 99.31% coverage) while
preserving genuine conclusions (zero discarded conclusions):
- Theorem 1.1: `k = 1, C₀ = 200` `O(T)` Tail-2 elimination in canonical `finsum` + `analyticOrderAt`;
- Theorem 1.2: `k = 2, C₀ = 200` shaved `(log C₁)^4` unweighted-partition Harper bound;
- Theorem 1.3: `c_*² = 8` and GUE `β = 3` Hölder gap `5 + 2√6 > 3`;
- Theorem 1.4: exact Gaussian-copula conditional-shift identity at `β = 3, k = 1, L_2 = 4, ρ = 1/2`,
  plus dyadic `Ncount` bridge check. -/
example (hRH : RiemannHypothesis) :
    (∃ K_B2 T₀ : ℝ, 0 < K_B2 ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, T₀ ≤ T →
        let zeros : Set ℂ :=
          {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
        let L_T : ℝ := Real.log (T / (2 * Real.pi))
        ∑ᶠ ρ ∈ zeros ∩ B_2 T 200,
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * (1 : ℝ))) ≤
          K_B2 * T * L_T ^ (((1 : ℝ) - 1) ^ 2)) ∧
    (∃ A_sh : ℝ, 0 < A_sh ∧
      ∀ C₁ : ℝ, 2 ≤ C₁ →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          let zeros : Set ℂ :=
            {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
          let L_T : ℝ := Real.log (T / (2 * Real.pi))
          ∑ᶠ ρ ∈ zeros ∩ B_L T 200 C₁,
            ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * (2 : ℝ))) ≤
            (200 : ℝ) ^ (2 : ℝ) * Real.exp (A_sh * C₁ ^ (2 * (2 : ℝ)) * (Real.log C₁) ^ 4) *
              T * L_T ^ (((2 : ℝ) - 1) ^ 2)) ∧
    (cStarSpread ^ 2 = 8 ∧ pairHolderDCrit 3 = 5 + 2 * Real.sqrt 6) ∧
    ((∫ p, Real.exp (2 * (1 : ℝ) * (G_gc 4 (1 / 2) p + E_gc 3 p)) ∂(stdGauss.prod stdGauss)) /
      (∫ p, Real.exp (2 * (1 : ℝ) * G_gc 4 (1 / 2) p) ∂(stdGauss.prod stdGauss)) =
      condShiftF 1 3 ((1 / 2 : ℝ) * Real.sqrt 4)) ∧
    ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 1000 < ρ.im ∧ ρ.im ≤ 2000},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) =
      (Zeta23.Ncount 1000 2000 : ℝ)) := by
  have h1 := (headline_thm1_opt_lambda_b2_closure hRH).1 (k := 1) (C₀ := 200) one_pos le_rfl (by norm_num)
  have h2 := (headline_thm2_shaved_harper_and_whitney hRH).2.1.1 (k := 2) (C₀ := 200) (by norm_num) (by norm_num)
  have h3 := headline_thm3_check10_advA_and_pair_wall
  have h4 := (headline_thm4_tail1_coupling_obstructions).1
    (β := 3) (k := 1) (L_2 := 4) (ρ := 1 / 2)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h1, h2, ⟨h3.1.1.1.1, h3.2.2.2.2.1⟩, h4.1, finsum_Ncount_eq_cast 1000 2000⟩

end MultiscaleBulk.Headline
