/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.PaperDefs
import MultiscaleBulk.Obstructions.Main
import Mathlib.Tactic

/-!
# Zero-`sorry` Solution — Shard 4: Tail-1 Obstructions & Girsanov-Saddle Decoupling (`SolutionObstructions`)

Discharges every theorem of `StatementObstructions.lean` directly from pure Mathlib with zero
`sorry` and zero custom axioms.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.PaperDefs

namespace MultiscaleBulk.Paper

noncomputable section

theorem thm4_near_double_psi_c {p_dbl : ℝ} {ψ : ℕ → ℝ} (hp : 0 < p_dbl)
    (hψ_pos : ∀ n, 0 < ψ n) (hψ_top : Tendsto ψ atTop atTop) :
    (∀ n, 0 < Real.sqrt (p_dbl / ψ n) ∧
      p_dbl / (Real.sqrt (p_dbl / ψ n)) ^ 2 = ψ n ∧
      2 * Real.pi ^ 2 * p_dbl * (Real.sqrt (p_dbl / ψ n)) ^ 2 =
        2 * Real.pi ^ 2 * p_dbl ^ 2 / ψ n) ∧
    Tendsto (fun n => Real.sqrt (p_dbl / ψ n)) atTop (𝓝 0) ∧
    Tendsto (fun n => 2 * Real.pi ^ 2 * p_dbl * (Real.sqrt (p_dbl / ψ n)) ^ 2) atTop (𝓝 0) :=
  MultiscaleBulk.Obstructions.barrier2_psi_c_O1_under_o1_error hp hψ_pos hψ_top

theorem thm4_surgical_pair_pinching {β : ℝ} (hβ2 : 2 < β) :
    ∀ {N : ℕ} {S : Finset (Fin N)} {d₀ G : Fin N → ℝ} {T L_T' c_N c_S : ℝ},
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
          (1 + (surgicalSpacings d₀ S (etaStarSurg β L_T' (Real.log L_T')) i) ^ (-2 : ℤ)) :=
  fun hT hLT hcN hcS hN hN_ge hS_ge hG_tail hG_nn =>
    MultiscaleBulk.Obstructions.surgical_pair_pinching_blowup_and_I1_preservation
      hβ2 hT hLT hcN hcS hN hN_ge hS_ge hG_tail hG_nn

theorem thm4_gaussian_copula_girsanov {β k L_2 ρ : ℝ}
    (hk : 0 < k) (hβ2k : 2 * k < β) (hL2 : 0 ≤ L_2) (hρ : |ρ| ≤ 1) :
    (∫ p, Real.exp (2 * k * (G_gc L_2 ρ p + E_gc β p)) ∂(stdGauss.prod stdGauss)) /
        (∫ p, Real.exp (2 * k * G_gc L_2 ρ p) ∂(stdGauss.prod stdGauss)) =
        girsanovTiltedF k β (ρ * Real.sqrt L_2) ∧
    Tendsto (fun lam => Real.log (girsanovTiltedF k β lam) / lam ^ 2) atTop
      (𝓝 (2 * k ^ 3 / (β - 2 * k))) ∧
    (∀ lam : ℕ → ℝ, (∀ n, 0 ≤ lam n) →
      ((∃ M : ℝ, ∀ n, girsanovTiltedF k β (lam n) ≤ M) ↔ (∃ C : ℝ, ∀ n, lam n ≤ C))) :=
  ⟨MultiscaleBulk.Obstructions.gaussian_copula_girsanov_tilting_identity hL2 hρ hk hβ2k,
   (MultiscaleBulk.Obstructions.gaussian_copula_rc_zero_and_O_T_iff hk hβ2k).1,
   (MultiscaleBulk.Obstructions.gaussian_copula_rc_zero_and_O_T_iff hk hβ2k).2.2⟩

theorem thm4_four_coupling_separation {β L_2 ρ θ : ℝ}
    (hβ2 : 2 < β) (hL2 : 0 ≤ L_2) (hρ : |ρ| ≤ 1) (hθ : |θ| ≤ 1) :
    ((∫ p, G_chi2 L_2 ρ p * E_chi2 β p ∂(stdGauss.prod (stdGauss.prod stdGauss)) = 0) ∧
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
        Tendsto (fun L => saddleDecoupledBulk β b L) atTop atTop)) :=
  ⟨MultiscaleBulk.Obstructions.chi2_coupling_zero_corr_and_exact_blowup hL2 hρ hβ2,
   MultiscaleBulk.Obstructions.fgm_coupling_pos_corr_and_O_T hθ hβ2 hL2,
   ⟨fun _ hc => (MultiscaleBulk.Obstructions.linear_factor_critical_threshold hβ2).1 hc,
    fun _ hc => (MultiscaleBulk.Obstructions.linear_factor_critical_threshold hβ2).2 hc⟩,
   MultiscaleBulk.Obstructions.saddle_decoupled_phase_transition hβ2⟩

end

end MultiscaleBulk.Paper
