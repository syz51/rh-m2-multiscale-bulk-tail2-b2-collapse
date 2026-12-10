/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import SolutionOptB2
import SolutionShavedHarper

/-!
# Five-Minute Referee Showcase — Table A Core `riemannZeta` Theorems (`Headline.lean`)

100% pure-Mathlib (zero `sorry`, zero custom axioms, zero avoidable statement weakenings)
showcase of the core actual-`riemannZeta` Table-A results in the companion manuscript, strictly
segregated from formalized classical/external prerequisites (which live in
`MultiscaleBulk/KnownExternalInputs.lean` and Table B of `lean/INDEX.md`) and from the
unconditional synthetic sharpness examples of Section 4 (which live in `StatementWalls.lean`).

## Modeling Conventions

Every nontrivial-zero sum on the user-facing statement surface below is stated directly in
canonical Mathlib primitives with **zero** `Zeta23` or `MultiscaleBulk` zero-sum wrappers:
- Dyadic zero set in `(T, 2 T]`:
  `zeros := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}`.
- Multiplicity-weighted discrete negative moment over a bulk subset `S : Set ℂ`:
  `∑ᶠ ρ ∈ zeros ∩ S, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k))`.
- Multiplicity-weighted horizontal shifted negative moment at shift `δ > 0`:
  `∑ᶠ ρ ∈ zeros ∩ S, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))`.
- Dyadic zero count: `Ncount := ∑ᶠ ρ ∈ zeros, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)`.

All bridges between these canonical `finsum` + `analyticOrderAt` expressions and internal helpers
are kept strictly `private` below.

## Table-A Core `riemannZeta` Exports
1. **`headline_thm1_opt_lambda_b2_closure` (Theorem 1.1):** Optimal-`λ_*` `B₂(C₀)` closure for all
   `k ∈ (0, 1]` (with `J_{-1}(T; B₂(C₀)) ≪_{C₀} T`, eliminating Tail 2 at `k ≤ 1`), peeled bulk
   `B₂^{(r)}(C₀)` horizontal and dyadic pair-shell closure (`J_{-1} ≪ T Δ^{-2}`), `B_{2q}(C₀)`
   critical curve `k ≤ q / (2q - 1)`, sharp phase-plane exponent `Θ_{B₂}(k) = max(0, (k - 1)/2)`
   for `k > 1`, and growing `C₀^*(T)` ceilings on `B_L` and `B_2`.
2. **`headline_thm2_shaved_harper_and_whitney` (Theorem 1.2):** Multi-scale bulk `B_L(C₀, C₁)` and
   shrinking local-density window `B_W(M₀, C₀, C_H / L_2)` all-`k > 0` closures, shaved
   `(log C₁)^4` unweighted-partition optimal-`λ` Harper for `k > 1` with growing-`C₁(T)` ceiling
   `L_4^{-2/k}`, and `T₀`-uniform stopped Harper linear Whitney-jump wall on `B_Whit`.
3. **`headline_prop_b2_quarter_ceiling` (Proposition 2.1):** Optimal-`λ_*` `1/4 * L_T` deterministic
   ceiling `-log ‖ζ(1/2 + α₀(T) + i γ₀)‖ ≤ (1/4) L_T + O_{C₀}(L_T L_3 / L_2)` on `B₂(C₀)`, halving
   Littlewood's global `1/2 * L_T` ceiling.
4. **`headline_prop_discrete_hor_moment_gt_half` (Proposition 2.2):** Multiplicity-weighted
   discrete horizontal negative moments `M_{-k}^{hor}(T; δ) ≪_k T L_T δ^{-k²}` for all `k > 1/2`
   across `c_k L_T^{-1/(2k)} L_2^{-1} ≤ δ ≤ 1/2` under RH alone (zero spacing/simplicity
   hypotheses; discrete zero-sum counterpart to Bui–Florea–Heycock 2026 Theorem 1.3).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter Set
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

private lemma finsum_M_hor_total_eq (k T δ : ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) =
      M_hor_total k T δ := by
  rw [← zerosIn_eq_raw T (2 * T),
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T))]
  unfold M_hor_total M_hor_subset zerosFinset
  simp only [Set.mem_univ, Finset.filter_true]
  rfl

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

/-! ## Proposition 2.1 — Optimal-`λ_*` `1/4 * L_T` Deterministic Ceiling on `B₂(C₀)` -/

theorem headline_prop_b2_quarter_ceiling {C₀ : ℝ} (hC₀ : 2 ≤ C₀) :
    ∃ C_ceil T₀ : ℝ, 0 < C_ceil ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        ∀ {ρ₀ : ℂ}, ρ₀ ∈ B_2 T C₀ → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
          let L_T : ℝ := Real.log (T / (2 * Real.pi))
          let L_2 : ℝ := Real.log (Real.log T)
          let L_3 : ℝ := Real.log (Real.log (Real.log T))
          let δ₀ : ℝ := 2 * Real.pi / L_T
          Real.log (‖riemannZeta (((1 / 2 + δ₀ : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖⁻¹) ≤
            (1 / 4 : ℝ) * L_T + C_ceil * (L_T * L_3 / L_2) := by
  obtain ⟨C_ceil, T₀, hCc, hT₀, hbd⟩ := prop_b2_quarter_ceiling hC₀
  refine ⟨C_ceil, T₀, hCc, hT₀, fun {T} hRH hT {ρ₀} hB2 hlo hhi => ?_⟩
  simpa only [MicroWindow.SeamC.W_delta, MultiscaleBulk.Bulk.alpha0,
    MultiscaleBulk.Bulk.L_T, MultiscaleBulk.Bulk.L_2, MultiscaleBulk.Bulk.L_3] using
    hbd hRH hT hB2 hlo hhi

/-! ## Proposition 2.2 — Multiplicity-Weighted Discrete Horizontal Moments (`k > 1/2`) -/

theorem headline_prop_discrete_hor_moment_gt_half {k : ℝ} (hk : 1 / 2 < k) :
    ∃ c_k K_hor T₀ : ℝ, 1 ≤ c_k ∧ 0 < K_hor ∧ 1000 ≤ T₀ ∧
      ∀ {T δ : ℝ}, RiemannHypothesis → T₀ ≤ T →
        let L_T : ℝ := Real.log (T / (2 * Real.pi))
        let L_2 : ℝ := Real.log (Real.log T)
        let zeros : Set ℂ :=
          {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
        c_k * L_T ^ (-(1 / (2 * k))) * L_2 ^ (-(1 : ℝ)) ≤ δ → δ ≤ 1 / 2 →
        ∑ᶠ ρ ∈ zeros,
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
            ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
          K_hor * T * L_T * δ ^ (-(k ^ 2)) := by
  obtain ⟨c_k, K_hor, T₀, hck, hK, hT₀, hbd⟩ := prop_discrete_hor_moment_gt_half hk
  refine ⟨c_k, K_hor, T₀, hck, hK, hT₀, fun {T δ} hRH hT hδlo hδhi => ?_⟩
  simpa only [finsum_M_hor_total_eq, MultiscaleBulk.Bulk.L_T, MultiscaleBulk.Bulk.L_2] using
    hbd hRH hT hδlo hδhi

end

/-! ## Concrete Non-Vacuity Witness (Zero Discarded Conclusions) -/

/-- Concrete non-vacuity witness simultaneously instantiating all four Table-A core `riemannZeta`
exports at the rich bulk threshold `C₀ = 200` (matching Remark 4.4's empirical 99.31% coverage)
while preserving genuine conclusions (zero discarded conclusions):
- Theorem 1.1: `k = 1, C₀ = 200` `O(T)` Tail-2 elimination in canonical `finsum` + `analyticOrderAt`;
- Theorem 1.2: `k = 2, C₀ = 200` shaved `(log C₁)^4` unweighted-partition Harper bound;
- Proposition 2.1: `C₀ = 200` optimal-`λ_*` `(1/4) L_T` ceiling on `B₂(200)`;
- Proposition 2.2: `k = 1` multiplicity-weighted discrete horizontal moment across `δ ≥ c₁ L_T^{-1/2} L_2^{-1}`,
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
    (∃ C_ceil T₀ : ℝ, 0 < C_ceil ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        ∀ {ρ₀ : ℂ}, ρ₀ ∈ B_2 T 200 → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
          let L_T : ℝ := Real.log (T / (2 * Real.pi))
          let L_2 : ℝ := Real.log (Real.log T)
          let L_3 : ℝ := Real.log (Real.log (Real.log T))
          let δ₀ : ℝ := 2 * Real.pi / L_T
          Real.log (‖riemannZeta (((1 / 2 + δ₀ : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)‖⁻¹) ≤
            (1 / 4 : ℝ) * L_T + C_ceil * (L_T * L_3 / L_2)) ∧
    (∃ c_1 K_hor T₀ : ℝ, 1 ≤ c_1 ∧ 0 < K_hor ∧ 1000 ≤ T₀ ∧
      ∀ {T δ : ℝ}, RiemannHypothesis → T₀ ≤ T →
        let L_T : ℝ := Real.log (T / (2 * Real.pi))
        let L_2 : ℝ := Real.log (Real.log T)
        let zeros : Set ℂ :=
          {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
        c_1 * L_T ^ (-(1 / (2 * (1 : ℝ)))) * L_2 ^ (-(1 : ℝ)) ≤ δ → δ ≤ 1 / 2 →
        ∑ᶠ ρ ∈ zeros,
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
            ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))) ≤
          K_hor * T * L_T * δ ^ (-((1 : ℝ) ^ 2))) ∧
    ((∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 1000 < ρ.im ∧ ρ.im ≤ 2000},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) =
      (Zeta23.Ncount 1000 2000 : ℝ)) := by
  have h1 := (headline_thm1_opt_lambda_b2_closure hRH).1 (k := 1) (C₀ := 200) one_pos le_rfl (by norm_num)
  have h2 := (headline_thm2_shaved_harper_and_whitney hRH).2.1.1 (k := 2) (C₀ := 200) (by norm_num) (by norm_num)
  have h3 := headline_prop_b2_quarter_ceiling (C₀ := 200) (by norm_num)
  have h4 := headline_prop_discrete_hor_moment_gt_half (k := 1) (by norm_num)
  exact ⟨h1, h2, h3, h4, finsum_Ncount_eq_cast 1000 2000⟩

end MultiscaleBulk.Headline
