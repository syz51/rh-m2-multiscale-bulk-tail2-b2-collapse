/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Phase-Plane, Double-Exponential, Surgical Saddle & Girsanov Laws (`MultiscaleBulk`)

Pure-Mathlib formalization of the exact algebraic/analytic exponents from the bundled waves
`707` (`companion-part`/`companion-part`), `710` (`P2`), and `711` (`P1`/`P2`):
1. `symmetric_clump_quartic_floor` (`710` `P2`): exact quartic identity & lower bound
   `((j - u)^2 + δ₀^2)((j + u)^2 + δ₀^2) = (j^2 + δ₀^2 - u^2)^2 + 4 δ₀^2 u^2 ≥ j^4` (`|u| ≤ δ₀`).
2. `phase_plane_exponent_theta` (`710` `P2`): exact RH-only fixed-`δ₀` phase-plane exponent
   `Θ(k, γ, θ_max) = max 0 (k (1 - γ) - θ_max / 2)` (`0` at `k = 1/2`, `1/2` at `k = 1`).
3. `d047_variational_lock_eH` (`714`/`707`): `e_H^*(k, 1) = max 0 (1 - 1 / (2k))` (`0` iff `k ≤ 1/2`).
4. `double_exp_stationarity_root` (`707` `companion-part`): exact optimal `λ_*(B)` solving the universal
   `θ_max = 1` double-exponential stationarity equation `1/λ + 2/(1 - λ) = B / λ^2`.
5. `surgical_saddle_exponent` (`707` `companion-part`): exact `J_{-1}^{surg}` exponent `2 / (β - 2)` for
   `p_* = β / (β - 2)` (`β > 2`, specializing to `p_* = 3`, exponent `2` at GUE `β = 3`).
6. `girsanov_saddle_exponent_and_rc` (`711` `P2`): exact Gaussian-copula blowup exponent
   `Δ_GC(k, β, ρ) = 2 k^3 ρ^2 / (β - 2k)` certifying `r_c^{GC}(β) = 0`.
7. `barrier2_threshold_psi_c` (`711` `P1`): exact `η`-splitting duality `J_ratio = p_dbl^2 / δ_err`.
8. `saddle_decoupled_b_star_threshold` (`711` `P2-B`): exact critical truncation
   `b_*(β) = 1 / (1 + √(2/β))` solving `2 b^2 / β = (1 - b)^2`.
-/

namespace MultiscaleBulk.CoreAux

/-- **Theorem 2.1 (`710` `P2` Symmetric Clump Quartic Floor):**
For all `j, u, δ₀ : ℝ`,
`((j - u)^2 + δ₀^2)((j + u)^2 + δ₀^2) = (j^2 + δ₀^2 - u^2)^2 + 4 δ₀^2 u^2`,
and whenever `u^2 ≤ δ₀^2` (`|u| ≤ |δ₀|`), this product is bounded below by `j^4`. -/
theorem symmetric_clump_quartic_floor (j u δ₀ : ℝ) :
    ((j - u) ^ 2 + δ₀ ^ 2) * ((j + u) ^ 2 + δ₀ ^ 2) =
      (j ^ 2 + δ₀ ^ 2 - u ^ 2) ^ 2 + 4 * δ₀ ^ 2 * u ^ 2
    ∧ (u ^ 2 ≤ δ₀ ^ 2 → j ^ 4 ≤ ((j - u) ^ 2 + δ₀ ^ 2) * ((j + u) ^ 2 + δ₀ ^ 2)) := by
  have hid : ((j - u) ^ 2 + δ₀ ^ 2) * ((j + u) ^ 2 + δ₀ ^ 2) =
      (j ^ 2 + δ₀ ^ 2 - u ^ 2) ^ 2 + 4 * δ₀ ^ 2 * u ^ 2 := by ring
  refine ⟨hid, ?_⟩
  intro hu
  rw [hid]
  have h1 : 0 ≤ δ₀ ^ 2 - u ^ 2 := sub_nonneg.mpr hu
  have h2 : j ^ 2 ≤ j ^ 2 + (δ₀ ^ 2 - u ^ 2) := by linarith
  have h3 : (j ^ 2) ^ 2 ≤ (j ^ 2 + (δ₀ ^ 2 - u ^ 2)) ^ 2 := by nlinarith [sq_nonneg j]
  have h4 : 0 ≤ 4 * δ₀ ^ 2 * u ^ 2 := by positivity
  nlinarith

/-- Exact RH-only phase-plane exponent `Θ(k, γ, θ_max) = max 0 (k (1 - γ) - θ_max / 2)`. -/
noncomputable def ThetaExp (k γ θmax : ℝ) : ℝ := max 0 (k * (1 - γ) - θmax / 2)

/-- **Theorem 2.2 (`710` `P2` Phase-Plane Exponent `Θ(k, γ, θ_max)`):**
Certifies the exact vanishing characterization `Θ = 0 ↔ k (1 - γ) ≤ θ_max / 2` and the four
canonical phase-plane points: `(1/2, 0, 1) ↦ 0`, `(1, 0, 1) ↦ 1/2`, `(1, 1/2, 1) ↦ 0`,
and `(1, 0, 2) ↦ 0`. -/
theorem phase_plane_exponent_theta :
    (∀ k γ θmax : ℝ, ThetaExp k γ θmax = 0 ↔ k * (1 - γ) ≤ θmax / 2)
    ∧ ThetaExp (1 / 2) 0 1 = 0
    ∧ ThetaExp 1 0 1 = 1 / 2
    ∧ ThetaExp 1 (1 / 2) 1 = 0
    ∧ ThetaExp 1 0 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k γ θmax
    unfold ThetaExp
    constructor
    · intro h
      have hle : k * (1 - γ) - θmax / 2 ≤ max 0 (k * (1 - γ) - θmax / 2) := le_max_right _ _
      linarith
    · intro h
      exact max_eq_left (by linarith)
  · unfold ThetaExp; norm_num
  · unfold ThetaExp; norm_num
  · unfold ThetaExp; norm_num
  · unfold ThetaExp; norm_num

/-- `supercritical-shift-barrier` variational shift deficit `e_H^*(k, θ_max) = max 0 (1 - θ_max / (2 k))`. -/
noncomputable def eHStar (k θmax : ℝ) : ℝ := max 0 (1 - θmax / (2 * k))

/-- **Theorem 2.3 (`supercritical-shift-barrier` / `714` Variational Lock on `B_2`):**
For `k > 0`, `e_H^*(k, 1) = 0 ↔ k ≤ 1/2`, with `e_H^*(1/2, 1) = 0` and `e_H^*(1, 1) = 1/2`. -/
theorem d047_variational_lock_eH :
    (∀ k : ℝ, 0 < k → (eHStar k 1 = 0 ↔ k ≤ 1 / 2))
    ∧ eHStar (1 / 2) 1 = 0
    ∧ eHStar 1 1 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    unfold eHStar
    have h2k : 0 < 2 * k := by linarith
    constructor
    · intro h
      have hle : 1 - 1 / (2 * k) ≤ 0 := by
        have := le_max_right (0 : ℝ) (1 - 1 / (2 * k))
        linarith
      have h1 : 1 ≤ 1 / (2 * k) := by linarith
      have h2 := (le_div_iff₀ h2k).mp h1
      linarith
    · intro hk12
      have h1 : 1 ≤ 1 / (2 * k) := (le_div_iff₀ h2k).mpr (by linarith)
      exact max_eq_left (by linarith)
  · unfold eHStar; norm_num
  · unfold eHStar; norm_num

/-- Optimal `λ_*(B) = 2 B / (B + 1 + √(B^2 + 6 B + 1))` for `707` `companion-part` double-exponential wall. -/
noncomputable def lamStar (B : ℝ) : ℝ :=
  2 * B / (B + 1 + Real.sqrt (B ^ 2 + 6 * B + 1))

/-- **Theorem 2.4 (`707` `companion-part` Universal Double-Exponential Stationarity Root):**
For every `B > 0`, `λ_*(B) ∈ (0, 1)` and satisfies the exact first-order optimality equation
`1 / λ_*(B) + 2 / (1 - λ_*(B)) = B / λ_*(B)^2` (equivalently `λ^2 + (B + 1) λ - B = 0` after
clearing denominators — Wait: `λ (1 - λ) + 2 λ^2 = B (1 - λ) ⟺ λ^2 + (B + 1) λ = B`!). -/
theorem double_exp_stationarity_root {B : ℝ} (hB : 0 < B) :
    0 < lamStar B ∧ lamStar B < 1
    ∧ 1 / lamStar B + 2 / (1 - lamStar B) = B / (lamStar B) ^ 2 := by
  set D := Real.sqrt (B ^ 2 + 6 * B + 1) with hD_def
  have hrad_pos : 0 < B ^ 2 + 6 * B + 1 := by nlinarith
  have hD_sq : D ^ 2 = B ^ 2 + 6 * B + 1 := Real.sq_sqrt hrad_pos.le
  have hD_gt : B + 1 < D := by
    have h1 : (B + 1) ^ 2 < D ^ 2 := by nlinarith
    have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
    nlinarith
  have hden_pos : 0 < B + 1 + D := by linarith
  have hlam_pos : 0 < lamStar B := div_pos (by linarith) hden_pos
  have hlam_lt1 : lamStar B < 1 := by
    unfold lamStar
    rw [div_lt_one hden_pos]
    linarith
  have h1m_pos : 0 < 1 - lamStar B := by linarith
  -- Key quadratic identity: lamStar(B)^2 + (B + 1) * lamStar(B) = B
  have hquad : (lamStar B) ^ 2 + (B + 1) * lamStar B = B := by
    unfold lamStar
    rw [← hD_def]
    field_simp [hden_pos.ne']
    nlinarith [hD_sq]
  refine ⟨hlam_pos, hlam_lt1, ?_⟩
  field_simp [hlam_pos.ne', h1m_pos.ne']
  nlinarith [hquad]

/-- **Theorem 2.5 (`707` `companion-part` Surgical Saddle `Z_surg(β)` Exact Blowup Exponent):**
For `β > 2`, setting `p_* = β / (β - 2)`, the surgical saddle-pinched ensemble with fraction
`p_surg ≈ L_T^{-p_*^2}` and spacing `η_* = p_surg^{1/β} ≈ L_T^{-p_*^2 / β}` achieves net `J_{-1}`
log-power `(2 p_* - 1) - p_*^2 + 2 (p_*^2 / β) = 2 / (β - 2) > 0`, specializing at GUE `β = 3` to
`p_* = 3`, `p_*^2 = 9`, `p_*^2 / β = 3`, and `J_{-1}^{surg}` exponent `2`. -/
theorem surgical_saddle_exponent :
    (∀ β : ℝ, 2 < β →
      let pStar := β / (β - 2)
      (2 * pStar - 1) - pStar ^ 2 + 2 * (pStar ^ 2 / β) = 2 / (β - 2)
      ∧ 0 < 2 / (β - 2))
    ∧ ((3 : ℝ) / (3 - 2) = 3 ∧ 2 / ((3 : ℝ) - 2) = 2) := by
  refine ⟨?_, by norm_num⟩
  intro β hβ
  have hβ0 : β ≠ 0 := by linarith
  have hβ2 : β - 2 ≠ 0 := by linarith
  refine ⟨?_, div_pos (by norm_num) (by linarith)⟩
  field_simp [hβ0, hβ2]
  ring

/-- Gaussian-copula Girsanov-tilt blowup exponent `Δ_GC(k, β, ρ) = 2 k^3 ρ^2 / (β - 2k)`. -/
noncomputable def DeltaGC (k β ρ : ℝ) : ℝ := 2 * k ^ 3 * ρ ^ 2 / (β - 2 * k)

/-- **Theorem 2.6 (`711` `P2-A` Exact Girsanov-Tilt Exponent & `r_c^{GC}(β) = 0`):**
For all `k > 0` and `β > 2 k`, `Δ_GC(k, β, ρ) ≥ 0`, and `Δ_GC(k, β, ρ) = 0 ↔ ρ = 0`
(strict positivity for every nonzero `ρ`), certifying zero critical correlation `r_c^{GC}(β) = 0`. -/
theorem girsanov_saddle_exponent_and_rc {k β ρ : ℝ} (hk : 0 < k) (hβ : 2 * k < β) :
    0 ≤ DeltaGC k β ρ
    ∧ (DeltaGC k β ρ = 0 ↔ ρ = 0)
    ∧ (0 < DeltaGC k β ρ ↔ ρ ≠ 0) := by
  unfold DeltaGC
  have hden : 0 < β - 2 * k := by linarith
  have hnum_coeff : 0 < 2 * k ^ 3 := by positivity
  refine ⟨div_nonneg (by positivity) hden.le, ?_, ?_⟩
  · constructor
    · intro h
      have h0 : 2 * k ^ 3 * ρ ^ 2 = 0 := (div_eq_zero_iff.mp h).resolve_right hden.ne'
      have hr2 : ρ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hnum_coeff.ne'
      exact sq_eq_zero_iff.mp hr2
    · intro h; subst h; simp
  · constructor
    · intro h hρ
      subst hρ
      simp at h
    · intro hρ
      have hr2 : 0 < ρ ^ 2 := sq_pos_of_ne_zero hρ
      exact div_pos (mul_pos hnum_coeff hr2) hden

/-- **Theorem 2.7 (`711` `P1` Barrier-2 Threshold Duality `ψ_c = δ_err^{-1}`):**
For any double-zero fraction `p_dbl > 0` and splitting scale `η > 0`, setting
`δ_err = p_dbl * η^2` and `J_ratio = p_dbl / η^2` yields `J_ratio = p_dbl^2 / δ_err`.
Consequently, for any super-constant bound `ψ > 0`, choosing `η = (p_dbl / ψ)^{1/2}` makes
`J_ratio = ψ` while `δ_err = p_dbl^2 / ψ` vanishes as `ψ → ∞`, forcing `ψ_c = O(1)` for `δ_err = o(1)`. -/
theorem barrier2_threshold_psi_c {p_dbl η ψ : ℝ} (hp : 0 < p_dbl) (hη : 0 < η) (hψ : 0 < ψ) :
    p_dbl / η ^ 2 = p_dbl ^ 2 / (p_dbl * η ^ 2)
    ∧ (let η_c := Real.sqrt (p_dbl / ψ)
       p_dbl / η_c ^ 2 = ψ ∧ p_dbl * η_c ^ 2 = p_dbl ^ 2 / ψ) := by
  have hp0 : p_dbl ≠ 0 := hp.ne'
  have hη2 : η ^ 2 ≠ 0 := by positivity
  have hψ0 : ψ ≠ 0 := hψ.ne'
  refine ⟨by field_simp [hp0, hη2], ?_⟩
  dsimp only
  have hsq : (Real.sqrt (p_dbl / ψ)) ^ 2 = p_dbl / ψ :=
    Real.sq_sqrt (div_nonneg hp.le hψ.le)
  rw [hsq]
  constructor
  · field_simp [hp0, hψ0]
  · field_simp [hp0, hψ0]

/-- Critical saddle-decoupling truncation `b_*(β) = 1 / (1 + √(2 / β))` (`711` `P2-B`). -/
noncomputable def bStar (β : ℝ) : ℝ := 1 / (1 + Real.sqrt (2 / β))

/-- **Theorem 2.8 (`711` `P2-B` Saddle-Decoupled Critical Truncation `b_*(β)`):**
For all `β > 2`, `b_*(β) ∈ (0, 1)` satisfies the exact balance `2 b_*(β)^2 / β = (1 - b_*(β))^2`,
and for any `b ∈ [0, 1]`, the bulk comonotonic saddle exponent `2 b^2 / β - (1 - b)^2` is
strictly negative if and only if `b < b_*(β)`. -/
theorem saddle_decoupled_b_star_threshold {β : ℝ} (hβ : 2 < β) :
    0 < bStar β ∧ bStar β < 1
    ∧ 2 * (bStar β) ^ 2 / β = (1 - bStar β) ^ 2
    ∧ (∀ b : ℝ, 0 ≤ b → b ≤ 1 → (2 * b ^ 2 / β - (1 - b) ^ 2 < 0 ↔ b < bStar β)) := by
  set s := Real.sqrt (2 / β) with hs_def
  have hβ_pos : 0 < β := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos (by norm_num) hβ_pos)
  have hs_sq : s ^ 2 = 2 / β := Real.sq_sqrt (div_nonneg (by norm_num) hβ_pos.le)
  have h1s_pos : 0 < 1 + s := by linarith
  have hb_pos : 0 < bStar β := div_pos zero_lt_one h1s_pos
  have hb_lt1 : bStar β < 1 := by
    unfold bStar
    rw [div_lt_one h1s_pos]
    linarith
  have hbal : 2 * (bStar β) ^ 2 / β = (1 - bStar β) ^ 2 := by
    unfold bStar
    rw [← hs_def]
    have h1 : 2 * (1 / (1 + s)) ^ 2 / β = (2 / β) / (1 + s) ^ 2 := by
      field_simp [h1s_pos.ne', hβ_pos.ne']
    have h2 : (1 - 1 / (1 + s)) ^ 2 = s ^ 2 / (1 + s) ^ 2 := by
      field_simp [h1s_pos.ne']
      ring
    rw [h1, h2, hs_sq]
  refine ⟨hb_pos, hb_lt1, hbal, ?_⟩
  intro b hb0 hb1
  have hrew : 2 * b ^ 2 / β - (1 - b) ^ 2 = (s * b - (1 - b)) * (s * b + (1 - b)) := by
    have : 2 * b ^ 2 / β = (s * b) ^ 2 := by
      calc 2 * b ^ 2 / β = (2 / β) * b ^ 2 := by ring
        _ = s ^ 2 * b ^ 2 := by rw [hs_sq]
        _ = (s * b) ^ 2 := by ring
    linarith [show (s * b) ^ 2 - (1 - b) ^ 2 = (s * b - (1 - b)) * (s * b + (1 - b)) by ring]
  have hsum_pos : 0 < s * b + (1 - b) := by
    by_cases hb_eq : b = 1
    · subst hb_eq; linarith
    · have hblt : b < 1 := lt_of_le_of_ne hb1 hb_eq
      have : 0 < 1 - b := by linarith
      have : 0 ≤ s * b := mul_nonneg hs_pos.le hb0
      linarith
  rw [hrew]
  constructor
  · intro hmul
    have hneg : s * b - (1 - b) < 0 := by nlinarith
    have hlt : b * (1 + s) < 1 := by linarith
    unfold bStar
    exact (lt_div_iff₀ h1s_pos).mpr hlt
  · intro hlt
    unfold bStar at hlt
    have h1 : b * (1 + s) < 1 := (lt_div_iff₀ h1s_pos).mp hlt
    have hneg : s * b - (1 - b) < 0 := by linarith
    nlinarith

/-- Concrete non-vacuity witness for `PhasePlaneAndSaddle`: symmetric clump quartic floor,
`Θ(1, 0, 1) = 1/2`, `e_H^*(1, 1) = 1/2`, `λ_*(2)` stationarity, GUE `β = 3` surgical saddle,
`Δ_GC(1, 3, 1/4) > 0`, and `b_*(3)` exact balance. -/
example :
    (3 : ℝ) ^ 4 ≤ ((3 - 1 / 2) ^ 2 + 1 ^ 2) * ((3 + 1 / 2) ^ 2 + 1 ^ 2)
    ∧ ThetaExp 1 0 1 = 1 / 2
    ∧ eHStar 1 1 = 1 / 2
    ∧ 1 / lamStar 2 + 2 / (1 - lamStar 2) = 2 / (lamStar 2) ^ 2
    ∧ 0 < DeltaGC 1 3 (1 / 4)
    ∧ 2 * (bStar 3) ^ 2 / 3 = (1 - bStar 3) ^ 2 :=
  ⟨(symmetric_clump_quartic_floor 3 (1 / 2) 1).2 (by norm_num),
   phase_plane_exponent_theta.2.2.1,
   d047_variational_lock_eH.2.2,
   (double_exp_stationarity_root (B := 2) (by norm_num)).2.2,
   (girsanov_saddle_exponent_and_rc (k := 1) (β := 3) (ρ := 1 / 4)
     (by norm_num) (by norm_num)).2.2.mpr (by norm_num),
   (saddle_decoupled_b_star_threshold (β := 3) (by norm_num)).2.2.1⟩

end MultiscaleBulk.CoreAux
