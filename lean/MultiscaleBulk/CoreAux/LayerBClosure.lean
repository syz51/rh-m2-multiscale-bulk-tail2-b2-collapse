/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MultiscaleBulk.CoreAux.CoreInequalities
import MultiscaleBulk.CoreAux.PhasePlaneAndSaddle

set_option autoImplicit false

/-!
# Typed abstract-interface Interface, Main Closure Theorem & Concrete Witnesses (`MultiscaleBulk`)

Encodes the RH-only analytic bridges (Hadamard factorization `(*)`, `BFH` [246] Lem. 2.1 + `HardGap`
golden-ratio shift unitarity with `C_2^L(C_1)`, Harper [195] + `BFM` [245] `L^1` moment bound on
`B_L(C_0, C_1)`, and Stieltjes window embedding `B_W ⊆ B_L`) in a named non-vacuous typed Lean
`structure`, proves the main RH-only closure + exact 2-tail reduction theorem, and exhibits concrete
non-vacuity witnesses across all four bundled waves (`714`, `707`, `710`, `711`).
-/

namespace MultiscaleBulk.CoreAux

open scoped BigOperators

/-- **Typed abstract-interface Interface `F146RHMultiscaleBulkLayerB`:**
Packages the RH-only analytic bounds feeding `MultiscaleBulk` Theorem 1 (Wave 29F `714`):
- Fixed `k > 0`, `C₀ ≥ 1`, `C₁ ≥ 0`, height floor `T₀ > 1`, and implied constant `K_Har > 0`
  depending only on `(k, C₀, C₁)` via `C_2^L(C_1) = (1 + C_1 / π) log φ`;
- `hadamard_shift_bridge`: Hadamard `(*)` + `HardGap` golden-ratio shift reduces `J_{-k}^L(T)` to
  `C₀^k * L_T^{-2k} * M_hor(T)` on `B_L(C₀, C₁)`;
- `harper_bfm_bulk_moment`: Harper [195] + `BFM` [245] (after dropping `1_{B_L} ≤ 1`) bounds the
  shifted horizontal moment `M_hor(T) ≤ K_Har * T * L_T^{1 + k^2}`;
- `window_subset_bulk`: shrinking local-`BLD` window `B_W` satisfies `J_{-k}^W(T) ≤ J_{-k}^L(T)`;
- `total_two_tail_decomp`: exact 2-tail decomposition `J_{-k}(T) ≤ J_{-k}^L(T) + J_{-k}^{loc}(T) + J_{-k}^{shift}(T)`. -/
structure F146RHMultiscaleBulkLayerB where
  k : ℝ
  C₀ : ℝ
  C₁ : ℝ
  T₀ : ℝ
  K_Har : ℝ
  hk_pos : 0 < k
  hC₀_ge : 1 ≤ C₀
  hC₁_nn : 0 ≤ C₁
  hT₀_pos : 1 < T₀
  hK_pos : 0 < K_Har
  L_T : ℝ → ℝ
  J_total : ℝ → ℝ
  J_bulk_L : ℝ → ℝ
  J_bulk_W : ℝ → ℝ
  J_tail_loc : ℝ → ℝ
  J_tail_shift : ℝ → ℝ
  M_hor : ℝ → ℝ
  hLT_pos : ∀ T, T₀ ≤ T → 1 < L_T T
  hadamard_shift_bridge : ∀ T, T₀ ≤ T →
    J_bulk_L T ≤ (C₀ ^ k) * (L_T T) ^ (-2 * k) * M_hor T
  harper_bfm_bulk_moment : ∀ T, T₀ ≤ T →
    M_hor T ≤ K_Har * T * (L_T T) ^ (1 + k ^ 2)
  window_subset_bulk : ∀ T, T₀ ≤ T →
    J_bulk_W T ≤ J_bulk_L T
  total_two_tail_decomp : ∀ T, T₀ ≤ T →
    J_total T ≤ J_bulk_L T + J_tail_loc T + J_tail_shift T

/-- **Main Theorem (`MultiscaleBulk` Theorem 1 — RH-Only Multi-Scale Bulk Closure & Two-Tail Reduction):**
Under `B : F146RHMultiscaleBulkLayerB`, setting `K_eff := C₀^k * K_Har > 0`, for every `T ≥ T₀`:
1. `J_{-k}^L(T) ≤ K_eff * T * L_T^{(k - 1)^2}`;
2. `J_{-k}^W(T) ≤ K_eff * T * L_T^{(k - 1)^2}`;
3. `J_{-k}(T) ≤ K_eff * T * L_T^{(k - 1)^2} + J_{-k}^{loc}(T) + J_{-k}^{shift}(T)`;
4. When `k = 1`, `J_{-1}^L(T) ≤ K_eff * T` and `J_{-1}^W(T) ≤ K_eff * T` (`O(T)` closure!). -/
theorem f146_rh_multiscale_bulk_closure (B : F146RHMultiscaleBulkLayerB) :
    let K_eff := B.C₀ ^ B.k * B.K_Har
    0 < K_eff
    ∧ (∀ T, B.T₀ ≤ T → B.J_bulk_L T ≤ K_eff * T * (B.L_T T) ^ ((B.k - 1) ^ 2))
    ∧ (∀ T, B.T₀ ≤ T → B.J_bulk_W T ≤ K_eff * T * (B.L_T T) ^ ((B.k - 1) ^ 2))
    ∧ (∀ T, B.T₀ ≤ T →
        B.J_total T ≤ K_eff * T * (B.L_T T) ^ ((B.k - 1) ^ 2) + B.J_tail_loc T + B.J_tail_shift T)
    ∧ (B.k = 1 → ∀ T, B.T₀ ≤ T → B.J_bulk_L T ≤ K_eff * T ∧ B.J_bulk_W T ≤ K_eff * T) := by
  intro K_eff
  have hC0_pos : 0 < B.C₀ := by linarith [B.hC₀_ge]
  have hCk_pos : 0 < B.C₀ ^ B.k := Real.rpow_pos_of_pos hC0_pos B.k
  have hKeff_pos : 0 < K_eff := mul_pos hCk_pos B.hK_pos
  have hbulk : ∀ T, B.T₀ ≤ T → B.J_bulk_L T ≤ K_eff * T * (B.L_T T) ^ ((B.k - 1) ^ 2) := by
    intro T hT
    have hL_gt1 : 1 < B.L_T T := B.hLT_pos T hT
    have hL_pos : 0 < B.L_T T := by linarith
    have hpow_pos : 0 < (B.L_T T) ^ (-2 * B.k) := Real.rpow_pos_of_pos hL_pos _
    have h1 := B.hadamard_shift_bridge T hT
    have h2 := B.harper_bfm_bulk_moment T hT
    have h3 : B.C₀ ^ B.k * (B.L_T T) ^ (-2 * B.k) * B.M_hor T ≤
        B.C₀ ^ B.k * (B.L_T T) ^ (-2 * B.k) * (B.K_Har * T * (B.L_T T) ^ (1 + B.k ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 (mul_pos hCk_pos hpow_pos).le
    have hcomb : (B.L_T T) ^ (-2 * B.k) * (B.L_T T) ^ (1 + B.k ^ 2) =
        (B.L_T T) ^ ((B.k - 1) ^ 2) := by
      rw [← Real.rpow_add hL_pos]
      congr 1
      ring
    calc B.J_bulk_L T
        ≤ B.C₀ ^ B.k * (B.L_T T) ^ (-2 * B.k) * B.M_hor T := h1
      _ ≤ B.C₀ ^ B.k * (B.L_T T) ^ (-2 * B.k) * (B.K_Har * T * (B.L_T T) ^ (1 + B.k ^ 2)) := h3
      _ = (B.C₀ ^ B.k * B.K_Har) * T * ((B.L_T T) ^ (-2 * B.k) * (B.L_T T) ^ (1 + B.k ^ 2)) := by
          ring
      _ = K_eff * T * (B.L_T T) ^ ((B.k - 1) ^ 2) := by rw [hcomb]
  have hwin : ∀ T, B.T₀ ≤ T → B.J_bulk_W T ≤ K_eff * T * (B.L_T T) ^ ((B.k - 1) ^ 2) :=
    fun T hT => (B.window_subset_bulk T hT).trans (hbulk T hT)
  have htot : ∀ T, B.T₀ ≤ T →
      B.J_total T ≤ K_eff * T * (B.L_T T) ^ ((B.k - 1) ^ 2) + B.J_tail_loc T + B.J_tail_shift T := by
    intro T hT
    have ht := B.total_two_tail_decomp T hT
    have hb := hbulk T hT
    linarith
  have hk1 : B.k = 1 → ∀ T, B.T₀ ≤ T → B.J_bulk_L T ≤ K_eff * T ∧ B.J_bulk_W T ≤ K_eff * T := by
    intro hk T hT
    have hL := hbulk T hT
    have hW := hwin T hT
    rw [hk] at hL hW
    simp only [sub_self, sq, mul_zero, Real.rpow_zero, mul_one] at hL hW
    exact ⟨hL, hW⟩
  exact ⟨hKeff_pos, hbulk, hwin, htot, hk1⟩

/-- **Typed abstract-interface Interface `F146ObstructionBundleLayerB`:**
Packages the three exact obstructions bundled with `MultiscaleBulk` (`707` `companion-part`, `710` `P2`, `711` `P2`):
1. Fixed-`δ₀` RH-only phase-plane floor at `(k, γ, θ_max) = (1, 0, 1)` (`Θ = 1/2`);
2. Surgical saddle `Z_surg(β)` lower-bound exponent `2 / (β - 2) > 0` for `β > 2`;
3. Gaussian-copula Girsanov-tilt blowup exponent `Δ_GC(1, β, ρ) > 0` for any `ρ ≠ 0`. -/
structure F146ObstructionBundleLayerB where
  β : ℝ
  ρ : ℝ
  hβ_gt2 : 2 < β
  hρ_ne0 : ρ ≠ 0
  fixed_delta_exponent : ℝ
  surgical_j1_exponent : ℝ
  girsanov_j1_exponent : ℝ
  hfixed_ge : ThetaExp 1 0 1 ≤ fixed_delta_exponent
  hsurg_ge : 2 / (β - 2) ≤ surgical_j1_exponent
  hgirsanov_ge : DeltaGC 1 β ρ ≤ girsanov_j1_exponent

/-- **Theorem 3.2 (Strict Positivity of All Three Bundled Obstruction Exponents):**
Every instance of `F146ObstructionBundleLayerB` has `fixed_delta_exponent ≥ 1/2 > 0`,
`surgical_j1_exponent ≥ 2 / (β - 2) > 0`, and `girsanov_j1_exponent ≥ Δ_GC(1, β, ρ) > 0`. -/
theorem f146_obstruction_bundle_strict_positivity (O : F146ObstructionBundleLayerB) :
    1 / 2 ≤ O.fixed_delta_exponent
    ∧ 0 < O.surgical_j1_exponent
    ∧ 0 < O.girsanov_j1_exponent := by
  have hθ : ThetaExp 1 0 1 = 1 / 2 := phase_plane_exponent_theta.2.2.1
  have hsurg : 0 < 2 / (O.β - 2) := (surgical_saddle_exponent.1 O.β O.hβ_gt2).2
  have hgc : 0 < DeltaGC 1 O.β O.ρ :=
    (girsanov_saddle_exponent_and_rc (k := 1) (β := O.β) (ρ := O.ρ)
      zero_lt_one (by linarith [O.hβ_gt2])).2.2.mpr O.hρ_ne0
  exact ⟨by linarith [O.hfixed_ge], lt_of_lt_of_le hsurg O.hsurg_ge,
    lt_of_lt_of_le hgc O.hgirsanov_ge⟩

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Witness #1: `C_2^L` unification (`HardGap` at `δ = 1/4` and `BLD` at `M₀ = 3`),
shift-kernel amplification at `b = 64`, and `G_n` MGF cancellation at `k = 1`. -/
example :
    C2Lin (Real.pi * (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ)) = Real.log goldenRatio / (1 / 4 : ℝ)
    ∧ C2Lin ((3 - 1 : ℝ) * Real.pi) = 3 * Real.log goldenRatio
    ∧ ((1 + (64 : ℝ)) ^ 2 + (64 : ℝ) ^ 2) / (1 + (64 : ℝ) ^ 2) - 1 =
        (64 ^ 2 + 2 * 64 : ℝ) / (1 + 64 ^ 2)
    ∧ (1 - 2 * (1 : ℝ) + (1 : ℝ) ^ 2 = 0) :=
  ⟨c2lin_unifies_f140_and_bld.1 (1 / 4) (by norm_num),
   c2lin_unifies_f140_and_bld.2.1 3,
   (kernel_ratio_asymptotic_identity (b := 64) (u := 64) (by norm_num) (by norm_num)).1,
   (gauss_mgf_k_exponent_cancellation.2.2.1 1).mpr rfl⟩

/-- Witness #2: Symmetric clump quartic floor (`j = 3, u = 1/2, δ₀ = 1`),
phase-plane lock `Θ(1, 0, 1) = 1/2`, `supercritical-shift-barrier` lock `e_H^*(1, 1) = 1/2`, and
double-exponential root stationarity at `B = 2`. -/
example :
    (3 : ℝ) ^ 4 ≤ ((3 - 1 / 2) ^ 2 + 1 ^ 2) * ((3 + 1 / 2) ^ 2 + 1 ^ 2)
    ∧ ThetaExp 1 0 1 = 1 / 2
    ∧ eHStar 1 1 = 1 / 2
    ∧ 1 / lamStar 2 + 2 / (1 - lamStar 2) = 2 / (lamStar 2) ^ 2 :=
  ⟨(symmetric_clump_quartic_floor 3 (1 / 2) 1).2 (by norm_num),
   phase_plane_exponent_theta.2.2.1,
   d047_variational_lock_eH.2.2,
   (double_exp_stationarity_root (B := 2) (by norm_num)).2.2⟩

/-- Witness #3: GUE `β = 3` surgical saddle (`p_* = 3`, exponent `2`),
Gaussian-copula `Δ_GC(1, 3, 1/4) > 0`, Barrier-2 duality at `p_dbl = 1/8, ψ = 100`,
and saddle-decoupled critical balance `2 b_*(3)^2 / 3 = (1 - b_*(3))^2`. -/
example :
    (2 * (3 : ℝ) - 1) - 3 ^ 2 + 2 * (3 ^ 2 / 3) = 2
    ∧ 0 < DeltaGC 1 3 (1 / 4)
    ∧ (1 / 8 : ℝ) / (Real.sqrt ((1 / 8 : ℝ) / 100)) ^ 2 = 100
    ∧ 2 * (bStar 3) ^ 2 / 3 = (1 - bStar 3) ^ 2 := by
  have hsurg := (surgical_saddle_exponent.1 3 (by norm_num)).1
  have hgc := (girsanov_saddle_exponent_and_rc (k := 1) (β := 3) (ρ := 1 / 4)
    (by norm_num) (by norm_num)).2.2.mpr (by norm_num)
  have hb2 := (barrier2_threshold_psi_c (p_dbl := 1 / 8) (η := 1 / 10) (ψ := 100)
    (by norm_num) (by norm_num) (by norm_num)).2.1
  have hbs := (saddle_decoupled_b_star_threshold (β := 3) (by norm_num)).2.2.1
  refine ⟨?_, hgc, hb2, hbs⟩
  norm_num at hsurg ⊢

/-- Witness #4: Concrete non-vacuity instance of `F146RHMultiscaleBulkLayerB` at `k = 1`,
`C₀ = 200`, `C₁ = 1`, `K_Har = 10`, instantiating `O(T)` closure `f146_rh_multiscale_bulk_closure`. -/
noncomputable def witnessBulkLayerB : F146RHMultiscaleBulkLayerB where
  k := 1
  C₀ := 200
  C₁ := 1
  T₀ := 100
  K_Har := 10
  hk_pos := by norm_num
  hC₀_ge := by norm_num
  hC₁_nn := by norm_num
  hT₀_pos := by norm_num
  hK_pos := by norm_num
  L_T := fun T => T
  J_total := fun T => 2000 * T + 5 * T + 3 * T
  J_bulk_L := fun T => 2000 * T
  J_bulk_W := fun T => 1000 * T
  J_tail_loc := fun T => 5 * T
  J_tail_shift := fun T => 3 * T
  M_hor := fun T => 10 * T * T ^ (2 : ℝ)
  hLT_pos := fun T hT => by linarith
  hadamard_shift_bridge := fun T hT => by
    have hTpos : (0 : ℝ) < T := by linarith
    have hpow : T ^ (-2 * (1 : ℝ)) * T ^ (2 : ℝ) = 1 := by
      rw [← Real.rpow_add hTpos]
      norm_num
    have h200 : (200 : ℝ) ^ (1 : ℝ) = 200 := Real.rpow_one 200
    rw [h200]
    refine le_of_eq ?_
    calc (2000 : ℝ) * T = 200 * (10 * T) * 1 := by ring
      _ = 200 * (10 * T) * (T ^ (-2 * (1 : ℝ)) * T ^ (2 : ℝ)) := by rw [hpow]
      _ = 200 * T ^ (-2 * (1 : ℝ)) * (10 * T * T ^ (2 : ℝ)) := by ring
  harper_bfm_bulk_moment := fun T _ => by
    norm_num
  window_subset_bulk := fun T hT => by linarith
  total_two_tail_decomp := fun _ _ => le_rfl

/-- Witness #5: Concrete non-vacuity instance of `F146ObstructionBundleLayerB` at GUE `β = 3`,
`ρ = 1/4`, instantiating `f146_obstruction_bundle_strict_positivity`. -/
noncomputable def witnessObstructionLayerB : F146ObstructionBundleLayerB where
  β := 3
  ρ := 1 / 4
  hβ_gt2 := by norm_num
  hρ_ne0 := by norm_num
  fixed_delta_exponent := 1 / 2
  surgical_j1_exponent := 2
  girsanov_j1_exponent := 1 / 8
  hfixed_ge := by rw [phase_plane_exponent_theta.2.2.1]
  hsurg_ge := by norm_num
  hgirsanov_ge := by unfold DeltaGC; norm_num

example : Nonempty F146RHMultiscaleBulkLayerB
    ∧ Nonempty F146ObstructionBundleLayerB
    ∧ (∀ T, witnessBulkLayerB.T₀ ≤ T →
        witnessBulkLayerB.J_bulk_L T ≤ (200 ^ (1 : ℝ) * 10) * T)
    ∧ 0 < witnessObstructionLayerB.girsanov_j1_exponent := by
  have hcl := f146_rh_multiscale_bulk_closure witnessBulkLayerB
  have hob := f146_obstruction_bundle_strict_positivity witnessObstructionLayerB
  exact ⟨⟨witnessBulkLayerB⟩, ⟨witnessObstructionLayerB⟩,
    fun T hT => (hcl.2.2.2.2 rfl T hT).1, hob.2.2⟩

end MultiscaleBulk.CoreAux
