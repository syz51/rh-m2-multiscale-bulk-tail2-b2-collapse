/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Solution

/-!
# Five-Minute Referee Showcase (`Headline.lean`)

Restates all four main theorems of the paper (every numbered clause of Theorems 1.1–1.4) directly
in raw Mathlib primitives (`riemannZeta`, `deriv riemannZeta`, `RiemannHypothesis`,
`Zeta23.zerosIn_finite`, `Zeta23.zeroMult`, `Real.log`, `Real.exp`, `MeasureTheory.integral`,
`ProbabilityTheory.gaussianReal`, and `Filter.Tendsto`), accompanied by a concrete non-vacuity
`example` witness instantiating all four theorems simultaneously.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory ProbabilityTheory Set Filter
open MultiscaleBulk.Bulk
open MultiscaleBulk.PaperDefs
open HardGapBarrier1 (w_lambda)
open MicroWindow.SeamC (primeSet)

namespace MultiscaleBulk.Headline

noncomputable section

/-- **Headline Theorem 1 (Complete Theorem 1.1 — RH-Only Multi-Scale Bulk Closure, Shrinking-Window
Embedding, Two-Tail Split, Optimal-`λ` Compression, `${}_2F_1` Finite `L^1`-Variance, and
Polynomial Tail-2 Law):**
Directly packages all six parts of Theorem 1.1 from Shard 1 (`SolutionBulk`). -/
theorem headline_thm1_multiscale_bulk_and_opt_lambda {k M₀ C₀ C₁ C_H : ℝ}
    (hRH : RiemannHypothesis) (hk : (1 / 2 : ℝ) ≤ k) (hM₀ : 1 ≤ M₀) (hC₀ : 1 ≤ C₀)
    (hC₁ : 0 ≤ C₁) (hCH : 0 < C_H) :
    -- (1) All-k multi-scale bulk B_L(C₀, C₁) closure & O(T) at k = 1
    ((∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T →
          M_hor_subset k T (alpha0 T) (B_L T C₀ C₁) ≤ K_Har * T * (L_T T) ^ (1 + k ^ 2) ∧
          J_neg_subset k T (B_L T C₀ C₁) ≤ C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2)) ∧
      (∃ K_1 T_1 : ℝ, 0 < K_1 ∧ 1000 ≤ T_1 ∧
        ∀ T : ℝ, T_1 ≤ T → J_neg_subset 1 T (B_L T C₀ C₁) ≤ C₀ * K_1 * T)) ∧
    -- (2) RH short-interval count, set inclusion B_W ⊆ B_L on zerosFinset T, and J_{-k} closure
    ((∃ T₀ C_CCM : ℝ, 1000 ≤ T₀ ∧ 0 < C_CCM ∧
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
            C₀ ^ k * K_W * T * (L_T T) ^ ((k - 1) ^ 2))) ∧
    -- (3) Exact two-tail split
    (∀ k' T C₀' C₁' : ℝ,
      J_neg_total k' T =
        J_neg_subset k' T (B_L T C₀' C₁') +
        J_neg_subset k' T (tail1_loc T C₀') +
        J_neg_subset k' T (tail2_shift T C₀' C₁')) ∧
    -- (4) Optimal-λ unique global minimization & logarithmic compression
    (∀ {C₁' : ℝ}, 0 < C₁' →
      lamOpt C₁' = Real.log (1 + 2 * Real.pi / C₁') ∧
      (∀ {lam : ℝ}, 0 < lam → C2Opt C₁' ≤ C2OptLam C₁' lam) ∧
      (∀ {lam : ℝ}, 0 < lam → lam ≠ lamOpt C₁' → C2Opt C₁' < C2OptLam C₁' lam) ∧
      Real.log (1 + C₁' / (2 * Real.pi)) < C2Opt C₁' ∧
      C2Opt C₁' < 1 + Real.log (1 + C₁' / (2 * Real.pi))) ∧
    -- (5) Exact ₂F₁ weight identity, finite L¹-variance excess I(λ) & prime-sum variance
    ((∀ {lam u : ℝ}, 0 < lam → 0 < u → u ≤ 1 →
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
            Real.log (Real.log x) + I_var lam + C_v)) ∧
    -- (6) Optimal-λ polynomial Tail-2 law (A_Har strictly independent of C₁')
    (∃ A_Har : ℝ, 0 < A_Har ∧
      ∀ C₁' : ℝ, 2 ≤ C₁' →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          J_neg_subset k T (B_L T C₀ C₁') ≤
            C₀ ^ k * Real.exp (A_Har * C₁' ^ (2 * k) * (Real.log C₁') ^ 8) *
              T * (L_T T) ^ ((k - 1) ^ 2)) :=
  ⟨MultiscaleBulk.Paper.thm1_multiscale_bulk_closure hRH hk hC₀ hC₁,
   MultiscaleBulk.Paper.thm1_shrinking_window_embedding hRH hk hM₀ hC₀ hCH,
   MultiscaleBulk.Paper.thm1_exact_two_tail_split,
   fun hC₁' => MultiscaleBulk.Paper.thm1_opt_lambda_compression hC₁',
   MultiscaleBulk.Paper.thm1_weight_2F1_and_L1_variance,
   MultiscaleBulk.Paper.thm1_opt_lambda_poly_tail2 hRH hk hC₀⟩

/-- **Headline Theorem 2 (Complete Theorem 1.2 — Spread-Clump Sharpness, Whitney-Jump Linear Wall,
and Admissible Hölder Envelope):**
Directly packages all three parts of Theorem 1.2 from Shard 2 (`SolutionSharpWhitney`). -/
theorem headline_thm2_sharpness_whitney_holder {k C₀ C₁_base c_GUE L₂ : ℝ} {M : ℕ}
    (hRH : RiemannHypothesis) (hk : 0 < k) (hC₀ : 1 ≤ C₀) (hC₁_base : 0 ≤ C₁_base)
    (hM : 2 ≤ M) (hcGUE : 0 < c_GUE) :
    -- (1a) Spread-clump integral & unique global maximizer c_* = 2√2
    (cStarSpread ^ 2 = 8 ∧ 0 < psiMaxSpread ∧
      psiMaxSpread = 2 * (Real.arctan (1 / Real.sqrt 2) - Real.arctan (1 / (2 * Real.sqrt 2))) ∧
      ∀ c : ℝ, 0 < c →
        (1 / c) * ∫ t in (1 : ℝ)..2, Real.log (1 + c ^ 2 / t ^ 2) = psiSpread c ∧
        psiSpread c ≤ psiMaxSpread ∧
        (c ≠ cStarSpread → psiSpread c < psiMaxSpread)) ∧
    -- (1b) Finite-M spread-clump bounds & sharp exponent 2
    ((spreadClumpC1 M ≤ Real.exp 1 ∧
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
        ∀ b : ℝ, 0 < b → spreadClumpH M' b / b ≤ C₁)) ∧
    -- (2) Golden-ratio cancellation & T₀-uniform linear Whitney-jump wall
    ((∀ B_star : ℝ, C2OptLam C₁_base PaperDefs.lamUnit / (PaperDefs.lamUnit / (2 * Real.pi * B_star)) =
        (C₁_base + Real.pi) * B_star) ∧
      (∃ c₀ B_crit K₀ T₀ : ℝ, 0 < c₀ ∧ 0 < B_crit ∧ 0 < K₀ ∧ 1000 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → ∀ B_star : ℝ, B_crit ≤ B_star →
          B_star ≤ c₀ * L_T T / (L_2 T) ^ 2 →
          J_neg_subset k T (B_Whit T C₀ C₁_base B_star) ≤
            K₀ * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) * B_star ^ (-(k ^ 2)) *
              Real.exp (2 * k * (C₁_base + Real.pi) * B_star))) ∧
    -- (3) Unique Hölder optimizer, admissible p = 2 GUE kill & p ≥ 1 symmetric clump preservation
    ((∀ {L Λ : ℝ}, 0 < L → 0 < Λ →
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
          2 * (m * Real.log m) - C₀' * m - (1 - 1 / p) * Λ_m)) :=
  ⟨MultiscaleBulk.Paper.thm2_spread_clump_psi_max,
   MultiscaleBulk.Paper.thm2_spread_clump_extremal hM,
   MultiscaleBulk.Paper.thm2_whitney_jump_linear_wall hRH hk hC₀ hC₁_base,
   MultiscaleBulk.Paper.thm2_admissible_holder_gue_and_clump (C₁_base := C₁_base) (L₂ := L₂) hcGUE⟩

/-- **Headline Theorem 3 (Complete Theorem 1.3 — Sub-Polynomial `B₂(C₀)` Collapse & Contrasts):**
Directly packages all three parts of Theorem 1.3 from Shard 3 (`SolutionB2Collapse`). -/
theorem headline_thm3_b2_collapse_and_contrasts {C₀ : ℝ} (hRH : RiemannHypothesis) (hC₀ : 1 ≤ C₀) :
    -- (1) Sub-polynomial B₂(C₀) collapse, T^{1+o(1)}, and Θ_{B₂} = 0 iff k ≤ 1
    ((∃ K_eff A₀ T₀ : ℝ, 0 < K_eff ∧ 0 < A₀ ∧ 1000 ≤ T₀ ∧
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
        ∀ᶠ T : ℝ in atTop, J_neg_subset k T (B_2 T C₀) ≤ T ^ (1 + ε))) ∧
    -- (2) Contrast A: fixed-gap symmetric-clump Stirling floor, interior hole peak & Θ(1,0,1) = 1/2
    (ThetaExp 1 0 1 = 1 / 2 ∧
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
              ((2 * (r : ℝ)) * Real.log L_T'))) ∧
    -- (3) Contrast B: spread-clump O(T) barrier inside B₂(e)
    ((∀ {M : ℕ}, 0 < M → spreadClumpC1 M ≤ Real.exp 1) ∧
      (∀ {C₁ ε ΔW_max : ℝ} {M : ℕ},
        2 ≤ M → 1 < C₁ → 0 < ε → ε ≤ 1 / 4 →
        (1 / 2 : ℝ) * (C₁ / psiMaxSpread) ^ 2 ≤ (M : ℝ) →
        (M : ℝ) ≤ (C₁ / psiMaxSpread) ^ 2 →
        ΔW_max ≤ (6 / 5 : ℝ) * ((M : ℝ) * Real.log (M : ℝ)) →
        (4 * Real.log 2) * (M : ℝ) + 3 ≤ (1 / 8 : ℝ) * ((M : ℝ) * Real.log (M : ℝ)) →
        (1 / 2 : ℝ) * Real.log C₁ ≤ Real.log (M : ℝ) →
        (1 / (16 * psiMaxSpread ^ 2)) * C₁ ^ 2 * Real.log C₁ ≤
          2 * spreadClumpDeltaW0 M - (1 + ε) * ΔW_max ∧
        spreadClumpC1 M ≤ Real.exp 1)) :=
  ⟨MultiscaleBulk.Paper.thm3_b2_subpoly_collapse hRH hC₀,
   MultiscaleBulk.Paper.thm3_no_b2_symmetric_clump_theta,
   MultiscaleBulk.Paper.thm3_b2_spread_clump_OT_barrier⟩

/-- **Headline Theorem 4 (Complete Theorem 1.4 — Tail-1 Obstructions & Girsanov-Saddle Decoupling):**
Directly packages all four parts of Theorem 1.4 from Shard 4 (`SolutionObstructions`). -/
theorem headline_thm4_tail1_obstructions {β k L_2 ρ θ p_dbl : ℝ} {ψ : ℕ → ℝ}
    (hβ2 : 2 < β) (hk : 0 < k) (hβ2k : 2 * k < β) (hL2 : 0 ≤ L_2)
    (hρ : |ρ| ≤ 1) (hθ : |θ| ≤ 1) (hp : 0 < p_dbl)
    (hψ_pos : ∀ n, 0 < ψ n) (hψ_top : Tendsto ψ atTop atTop) :
    -- (1) Near-double splitting threshold ψ_c = O(1)
    ((∀ n, 0 < Real.sqrt (p_dbl / ψ n) ∧
        p_dbl / (Real.sqrt (p_dbl / ψ n)) ^ 2 = ψ n ∧
        2 * Real.pi ^ 2 * p_dbl * (Real.sqrt (p_dbl / ψ n)) ^ 2 =
          2 * Real.pi ^ 2 * p_dbl ^ 2 / ψ n) ∧
      Tendsto (fun n => Real.sqrt (p_dbl / ψ n)) atTop (𝓝 0) ∧
      Tendsto (fun n => 2 * Real.pi ^ 2 * p_dbl * (Real.sqrt (p_dbl / ψ n)) ^ 2) atTop (𝓝 0)) ∧
    -- (2) Surgical pair-pinching past β > 2
    (∀ {N : ℕ} {S : Finset (Fin N)} {d₀ G : Fin N → ℝ} {T L_T' c_N c_S : ℝ},
      0 < T → Real.exp 1 < L_T' → 0 < c_N → 0 < c_S → 0 < N →
      c_N * T * L_T' ≤ (N : ℝ) →
      c_S * pSurgFrac β L_T' (Real.log L_T') ≤ (S.card : ℝ) / (N : ℝ) →
      (∀ i ∈ S, pStarSurg β * Real.log L_T' ≤ G i) →
      (∀ i : Fin N, 0 ≤ Real.exp (2 * G i) *
        (1 + (surgicalSpacings d₀ S (etaStarSurg β L_T' (Real.log L_T')) i) ^ (-2 : ℤ))) →
      (pSurgFrac β L_T' (Real.log L_T') * L_T' ^ (2 * pStarSurg β - 1) =
          L_T' ^ (-(4 / (β - 2) ^ 2)) * (Real.log L_T') ^ (-(1 / 2 : ℝ)) ∧
        0 < 4 / (β - 2) ^ 2) ∧
      c_N * c_S * T * L_T' ^ (2 / (β - 2)) * (Real.log L_T') ^ (-(1 / 2 : ℝ) + 1 / β) ≤
        L_T' ^ (-2 : ℝ) * ∑ i : Fin N, Real.exp (2 * G i) *
          (1 + (surgicalSpacings d₀ S (etaStarSurg β L_T' (Real.log L_T')) i) ^ (-2 : ℤ))) ∧
    -- (3) Exact Gaussian-copula Girsanov identity & r_c^{GC}(β) = 0
    ((∫ p, Real.exp (2 * k * (G_gc L_2 ρ p + E_gc β p)) ∂(stdGauss.prod stdGauss)) /
        (∫ p, Real.exp (2 * k * G_gc L_2 ρ p) ∂(stdGauss.prod stdGauss)) =
        girsanovTiltedF k β (ρ * Real.sqrt L_2) ∧
      Tendsto (fun lam => Real.log (girsanovTiltedF k β lam) / lam ^ 2) atTop
        (𝓝 (2 * k ^ 3 / (β - 2 * k))) ∧
      (∀ lam : ℕ → ℝ, (∀ n, 0 ≤ lam n) →
        ((∃ M : ℝ, ∀ n, girsanovTiltedF k β (lam n) ≤ M) ↔ (∃ C : ℝ, ∀ n, lam n ≤ C)))) ∧
    -- (4) Four-coupling separation: χ₂², FGM, linear factor c_c = (β-2)/2, saddle-decoupled b_*(β)
    (((∫ p, G_chi2 L_2 ρ p * E_chi2 β p ∂(stdGauss.prod (stdGauss.prod stdGauss)) = 0) ∧
        (∫ p, Real.exp (2 * (G_chi2 L_2 ρ p + E_chi2 β p))
            ∂(stdGauss.prod (stdGauss.prod stdGauss))) / Real.exp L_2 =
          (β / (β - 2)) * Real.exp (2 * ρ ^ 2 * L_2 / (β - 2))) ∧
      (((∀ z : ℝ, ∫ v in Ioo (0 : ℝ) 1, fgmDensity θ z v = 1) ∧
          (∀ v : ℝ, ∫ z, fgmDensity θ z v ∂stdGauss = 1) ∧
          ∫ p : ℝ × ℝ, fgmDensity θ p.1 p.2 * p.1
            ∂(stdGauss.prod (volume.restrict (Ioo (0 : ℝ) 1))) = 0) ∧
        (∫ p : ℝ × ℝ, fgmDensity θ p.1 p.2 * (p.1 * (-(1 / β) * Real.log (1 - p.2)))
            ∂(stdGauss.prod (volume.restrict (Ioo (0 : ℝ) 1))) =
          θ / (2 * β * Real.sqrt Real.pi)) ∧
        (∫ p : ℝ × ℝ, fgmDensity θ p.1 p.2 *
            Real.exp (2 * (Real.sqrt (L_2 / 2) * p.1 + -(1 / β) * Real.log (1 - p.2)))
            ∂(stdGauss.prod (volume.restrict (Ioo (0 : ℝ) 1)))) / Real.exp L_2 ≤
          2 * β / (β - 2)) ∧
      ((∀ c : ℝ, c < (β - 2) / 2 →
          ∫ t in Ioi (0 : ℝ), Real.exp (2 * (1 + c) * t) * (β * Real.exp (-β * t)) =
            β / (β - 2 * (1 + c))) ∧
        (∀ c : ℝ, (β - 2) / 2 ≤ c →
          ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (2 * (1 + c) * t) * (β * Real.exp (-β * t))) = ⊤)) ∧
      ((∀ b : ℝ, 0 ≤ b → b < bStar β →
          Tendsto (fun L => saddleDecoupledBulk β b L) atTop (𝓝 0)) ∧
        (∀ b : ℝ, bStar β < b → b < 1 →
          Tendsto (fun L => saddleDecoupledBulk β b L) atTop atTop))) :=
  ⟨MultiscaleBulk.Paper.thm4_near_double_psi_c hp hψ_pos hψ_top,
   MultiscaleBulk.Paper.thm4_surgical_pair_pinching hβ2,
   MultiscaleBulk.Paper.thm4_gaussian_copula_girsanov hk hβ2k hL2 hρ,
   MultiscaleBulk.Paper.thm4_four_coupling_separation hβ2 hL2 hρ hθ⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness instantiating all four Headline Theorems simultaneously at
`k = 1`, `C₀ = 200`, `C₁ = 10`, `M₀ = 3`, `C_H = 1`, `M = 8`, and GUE `β = 3, ρ = 1/2, θ = 1`. -/
example (hRH : RiemannHypothesis) :
    (J_neg_total 1 1000 =
      J_neg_subset 1 1000 (B_L 1000 200 10) +
      J_neg_subset 1 1000 (tail1_loc 1000 200) +
      J_neg_subset 1 1000 (tail2_shift 1000 200 10)) ∧
    (cStarSpread ^ 2 = 8 ∧ spreadClumpC1 8 ≤ Real.exp 1) ∧
    ThetaExp 1 0 1 = 1 / 2 ∧
    (∫ p, G_chi2 4 (1 / 2) p * E_chi2 3 p ∂(stdGauss.prod (stdGauss.prod stdGauss)) = 0) := by
  have h1 := headline_thm1_multiscale_bulk_and_opt_lambda (k := 1) (M₀ := 3) (C₀ := 200)
    (C₁ := 10) (C_H := 1) hRH (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
  have h2 := headline_thm2_sharpness_whitney_holder (k := 1) (C₀ := 200) (C₁_base := 10)
    (c_GUE := 1 / 4) (L₂ := 12) (M := 8) hRH one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h3 := headline_thm3_b2_collapse_and_contrasts (C₀ := 200) hRH (by norm_num)
  have h4 := headline_thm4_tail1_obstructions (β := 3) (k := 1) (L_2 := 4) (ρ := 1 / 2) (θ := 1)
    (p_dbl := 1 / 8) (ψ := fun n => (n : ℝ) + 1)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun n => by positivity) (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  exact ⟨h1.2.2.1 1 1000 200 10, ⟨h2.1.1, h2.2.1.1.1⟩, h3.2.1.1, h4.2.2.2.1.1⟩

end MultiscaleBulk.Headline
