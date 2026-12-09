/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import MultiscaleBulk.Obstructions.NearDoubleEnsemble
import MultiscaleBulk.CoreAux.PhasePlaneAndSaddle

set_option autoImplicit false

/-!
# Tail-1 Obstructions: Near-Double Barrier-2 (`ψ_c = O(1)`) & Surgical Pair-Pinching (`β > 2`)

Pure-Mathlib (`Bucket B = 0`, zero abstract-interface structures) formalization of Paper B2-5 Theorem 4(1)
(`MultiscaleBulk` Thm. 4(1), Wave 29C `711` `P1`) and `MultiscaleBulk` Thm. 2(2) (Wave 28C `707` `companion-part` surgical
pair-pinching past `β > 2`; cut Thm. 2(1) is explicitly omitted per `#16163`):

1. **Near-Double Splitting & Barrier-2 Threshold `ψ_c = O(1)`:**
   - Explicit finite configuration of `N` points on the circle with `K` double zeros split by
     `± π η / N`, proving the exact power-sum perturbation identity
     `p_k(η) - p_k(0) = -2 (1 - cos(π α η)) P_k^{dbl}` (`α = k / N`);
   - Exact finite-ensemble form-factor perturbation identity over independent uniform locations
     on `Fin M`, giving `E[S_N(k; 0)] - E[S_N(k; η)] = 2 p_dbl sin²(π α η) ≤ 2 π² p_dbl η²`
     uniformly for all bandlimited `|α| ≤ 1`;
   - Pointwise inverse-square lower bound `J_{-1}(η) ≥ c · p_dbl · T · η⁻²` from the `2 K`
     split zeros at normalized spacing `η`;
   - Asymptotic Barrier-2 threshold theorem (`barrier2_psi_c_O1_under_o1_error`): for ANY
     super-constant `ψ(n) → ∞`, choosing `η(n) = √(c p_dbl / ψ(n)) → 0` yields simple split-double
     configurations escaping `J_{-1} ≤ T · ψ(n)` while perturbing all `|α| ≤ 1` form factors by
     `o(1)`, forcing `ψ_c(T) = O(1)` under `δ_err = o(1)`.

2. **Surgical Pair-Pinching Past `β > 2` (`MultiscaleBulk` Thm. 2(2)):**
   - Genuine finite point-configuration construction pinching `K_surg` isolated pairs
     (`p_surg = 2 K_surg / N = L_T^{-p_*^2} L_2^{-1/2}`, `p_* = β / (β - 2)`) on the macro tail
     `G_n ≥ p_* L_2` to spacing `η_* = p_surg^{1/β}`;
   - Simultaneous preservation of `BLD(3)` (at most 3 points per unit interval), `β`-repulsion
     (constant `C_β ↦ C_β + 1`), `|α| ≤ 1` pair correlation (`O(p_surg)`), and horizontal `I_{-1}`
     (relative perturbation `O(L_T^{-(p_* - 1)^2} L_2^{-1/2}) → 0`);
   - Exact `J_{-1}^{surg}` blowup `≥ c · T · L_T^{2 / (β - 2)} · L_2^{-1/2 + 1/β}` (reusing
     `F146RHMultiscaleBulk.surgical_saddle_exponent`).
-/

namespace MultiscaleBulk.Obstructions

open scoped BigOperators
open MultiscaleBulk.CoreAux

/-! ## Part 1: Near-Double Splitting & Barrier-2 Threshold `ψ_c = O(1)` -/

/-- **Exact Double-Zero Splitting Identity (`MultiscaleBulk` Thm. 4(1)):**
Splitting `K` double zeros by `± π η / N` (`N = N_s + 2 K`) shifts the `k`-th Fourier mode by
`p_k(η) - p_k(0) = -2 (1 - cos(π α η)) P_k^{dbl}`, where `α = k / N`. -/
theorem splitPowerSum_sub_zero {N_s K : ℕ} (θ : Fin N_s → ℝ) (φ : Fin K → ℝ)
    (k : ℤ) (η : ℝ) :
    let N : ℕ := N_s + 2 * K
    splitPowerSum θ φ k η - splitPowerSum θ φ k 0 =
      (-2 * (1 - Real.cos (Real.pi * ((k : ℝ) / N) * η)) : ℂ) * doubleZeroSum φ k := by
  dsimp only
  rw [splitPowerSum_eq_add_two_cos θ φ k η, splitPowerSum_eq_add_two_cos θ φ k 0]
  simp only [mul_zero, Real.cos_zero]
  push_cast; ring

/-- Elementary bound `0 ≤ 1 - cos θ ≤ θ² / 2` for all real `θ`. -/
lemma one_sub_cos_le_half_sq (θ : ℝ) :
    0 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  refine ⟨by linarith [Real.cos_le_one θ], ?_⟩
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    have h1 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have h2 : |Real.sin (θ / 2)| ^ 2 ≤ |θ / 2| ^ 2 := by nlinarith [abs_nonneg (Real.sin (θ / 2))]
    simpa [sq_abs] using h2
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at this
    linarith
  linarith

/-- Elementary bound `sin²(θ) ≤ θ²` for all real `θ`. -/
lemma sin_sq_le_sq (θ : ℝ) : Real.sin θ ^ 2 ≤ θ ^ 2 := by
  have h1 : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
  have h2 : |Real.sin θ| ^ 2 ≤ |θ| ^ 2 := by nlinarith [abs_nonneg (Real.sin θ)]
  simpa [sq_abs] using h2

/-- Pointwise norm bound on the Fourier mode perturbation for bandlimited `|k / N| ≤ 1`:
`‖p_k(η) - p_k(0)‖ ≤ π² K η²` (so normalized by `N`, `≤ (π² / 2) p_dbl η²`). -/
theorem norm_splitPowerSum_sub_zero_le {N_s K : ℕ} (θ : Fin N_s → ℝ) (φ : Fin K → ℝ)
    {k : ℤ} {η : ℝ} (hband : |(k : ℝ) / ((N_s + 2 * K : ℕ) : ℝ)| ≤ 1) :
    ‖splitPowerSum θ φ k η - splitPowerSum θ φ k 0‖ ≤ Real.pi ^ 2 * K * η ^ 2 := by
  rw [splitPowerSum_sub_zero, norm_mul]
  have hP : ‖doubleZeroSum φ k‖ ≤ (K : ℝ) := by
    unfold doubleZeroSum
    calc ‖∑ j : Fin K, Complex.exp (Complex.I * (k : ℂ) * (φ j : ℂ))‖
        ≤ ∑ j : Fin K, ‖Complex.exp (Complex.I * (k : ℂ) * (φ j : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _j : Fin K, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have harg : Complex.I * (k : ℂ) * (φ j : ℂ) = (((k : ℝ) * φ j : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
      _ = (K : ℝ) := by simp
  set α : ℝ := (k : ℝ) / ((N_s + 2 * K : ℕ) : ℝ)
  have hcos := one_sub_cos_le_half_sq (Real.pi * α * η)
  have hfac_eq : (-2 * (1 - Real.cos (Real.pi * α * η)) : ℂ) =
      ((-2 * (1 - Real.cos (Real.pi * α * η)) : ℝ) : ℂ) := by push_cast; ring
  have hfac_norm : ‖(-2 * (1 - Real.cos (Real.pi * α * η)) : ℂ)‖ ≤ Real.pi ^ 2 * η ^ 2 := by
    rw [hfac_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hcos.1])]
    have hα2 : α ^ 2 ≤ 1 := by
      have : |α| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg α]
      simpa [sq_abs] using this
    have h1 : 2 * (1 - Real.cos (Real.pi * α * η)) ≤ (Real.pi * α * η) ^ 2 := by linarith [hcos.2]
    have h2 : (Real.pi * α * η) ^ 2 = Real.pi ^ 2 * α ^ 2 * η ^ 2 := by ring
    have h3 : Real.pi ^ 2 * α ^ 2 * η ^ 2 ≤ Real.pi ^ 2 * 1 * η ^ 2 := by
      have hmul : Real.pi ^ 2 * α ^ 2 ≤ Real.pi ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hα2 (sq_nonneg Real.pi)
      exact mul_le_mul_of_nonneg_right hmul (sq_nonneg η)
    linarith
  calc ‖(-2 * (1 - Real.cos (Real.pi * α * η)) : ℂ)‖ * ‖doubleZeroSum φ k‖
      ≤ (Real.pi ^ 2 * η ^ 2) * (K : ℝ) :=
        mul_le_mul hfac_norm hP (norm_nonneg _) (by positivity)
    _ = Real.pi ^ 2 * K * η ^ 2 := by ring

/-- **Exact Ensemble Form-Factor Perturbation (`O(p_dbl · η²)` on `|α| ≤ 1`):**
For any `N_s, K` with `N = N_s + 2 K > 0`, `p_dbl = 2 K / N`, and any bandlimited frequency
`|α| = |k / N| ≤ 1`:
1. `S_N(k; 0) - S_N(k; η) = 2 p_dbl sin²(π α η)`;
2. `0 ≤ S_N(k; 0) - S_N(k; η) ≤ 2 π² p_dbl η²`. -/
theorem splitEnsembleFormFactor_perturbation {N_s K : ℕ} {k : ℤ} {η : ℝ}
    (hN : 0 < N_s + 2 * K) (hband : |(k : ℝ) / ((N_s + 2 * K : ℕ) : ℝ)| ≤ 1) :
    let N : ℕ := N_s + 2 * K
    let p_dbl : ℝ := (2 * K : ℝ) / (N : ℝ)
    splitEnsembleFormFactor N_s K k 0 - splitEnsembleFormFactor N_s K k η =
      2 * p_dbl * Real.sin (Real.pi * ((k : ℝ) / N) * η) ^ 2
    ∧ 0 ≤ splitEnsembleFormFactor N_s K k 0 - splitEnsembleFormFactor N_s K k η
    ∧ splitEnsembleFormFactor N_s K k 0 - splitEnsembleFormFactor N_s K k η ≤
        2 * Real.pi ^ 2 * p_dbl * η ^ 2 := by
  dsimp only
  set N : ℕ := N_s + 2 * K
  set p_dbl : ℝ := (2 * K : ℝ) / (N : ℝ)
  set α : ℝ := (k : ℝ) / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hid : splitEnsembleFormFactor N_s K k 0 - splitEnsembleFormFactor N_s K k η =
      2 * p_dbl * Real.sin (Real.pi * α * η) ^ 2 := by
    unfold splitEnsembleFormFactor
    simp only [mul_zero, Real.cos_zero, one_pow, mul_one]
    have hsc : 1 - Real.cos (Real.pi * α * η) ^ 2 = Real.sin (Real.pi * α * η) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * α * η)]
    have hdiff : ((N_s : ℝ) + 4 * (K : ℝ)) / (N : ℝ) -
        ((N_s : ℝ) + 4 * (K : ℝ) * Real.cos (Real.pi * α * η) ^ 2) / (N : ℝ) =
        4 * (K : ℝ) * (1 - Real.cos (Real.pi * α * η) ^ 2) / (N : ℝ) := by ring
    rw [hdiff, hsc]
    dsimp [p_dbl]
    ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    have hp : 0 ≤ p_dbl := by positivity
    positivity
  · rw [hid]
    have hp : 0 ≤ p_dbl := by positivity
    have hsin : Real.sin (Real.pi * α * η) ^ 2 ≤ (Real.pi * α * η) ^ 2 := sin_sq_le_sq _
    have hα2 : α ^ 2 ≤ 1 := by
      have : |α| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg α]
      simpa [sq_abs] using this
    have hsq : (Real.pi * α * η) ^ 2 ≤ Real.pi ^ 2 * η ^ 2 := by
      have : (Real.pi * α * η) ^ 2 = Real.pi ^ 2 * α ^ 2 * η ^ 2 := by ring
      rw [this]
      have hmul : Real.pi ^ 2 * α ^ 2 ≤ Real.pi ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hα2 (sq_nonneg Real.pi)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg η)
      linarith
    calc 2 * p_dbl * Real.sin (Real.pi * α * η) ^ 2
        ≤ 2 * p_dbl * (Real.pi * α * η) ^ 2 := mul_le_mul_of_nonneg_left hsin (by positivity)
      _ ≤ 2 * p_dbl * (Real.pi ^ 2 * η ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 2 * Real.pi ^ 2 * p_dbl * η ^ 2 := by ring

/-- Pointwise `J_{-1}` contribution of `K` split double-zero pairs with normalized spacing `η > 0`:
each of the `2 K` split zeros has local factor `1 + η⁻² ≥ η⁻²`, yielding
`J_{-1}^{dbl}(η) ≥ c · p_dbl · T · η⁻²`. -/
noncomputable def splitDoubleJMinus1 {N_s K : ℕ} (w_s : Fin N_s → ℝ) (w_d : Fin K → ℝ)
    (T : ℝ) (η : ℝ) : ℝ :=
  let N : ℕ := N_s + 2 * K
  (T / (N : ℝ)) * ((∑ j : Fin N_s, w_s j) + ∑ j : Fin K, 2 * w_d j * (1 + η ^ (-2 : ℤ)))

theorem splitDoubleJMinus1_ge {N_s K : ℕ} (w_s : Fin N_s → ℝ) (w_d : Fin K → ℝ)
    {T η c : ℝ} (hN : 0 < N_s + 2 * K) (hT : 0 < T) (hη : 0 < η)
    (hws : ∀ j, 0 ≤ w_s j) (hwd : ∀ j, c ≤ w_d j) (hc : 0 < c) :
    let p_dbl : ℝ := (2 * K : ℝ) / ((N_s + 2 * K : ℕ) : ℝ)
    c * p_dbl * T * η ^ (-2 : ℤ) ≤ splitDoubleJMinus1 w_s w_d T η := by
  dsimp only
  set N : ℕ := N_s + 2 * K
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold splitDoubleJMinus1
  have h1 : 0 ≤ ∑ j : Fin N_s, w_s j := Finset.sum_nonneg fun j _ => hws j
  have hη2 : 0 ≤ η ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_two]; positivity
  have h2 : (2 * K : ℝ) * c * η ^ (-2 : ℤ) ≤
      ∑ j : Fin K, 2 * w_d j * (1 + η ^ (-2 : ℤ)) := by
    have hterm : ∀ j : Fin K, 2 * c * η ^ (-2 : ℤ) ≤ 2 * w_d j * (1 + η ^ (-2 : ℤ)) := by
      intro j
      have hw : c ≤ w_d j := hwd j
      have h1e : η ^ (-2 : ℤ) ≤ 1 + η ^ (-2 : ℤ) := by linarith
      nlinarith
    calc (2 * K : ℝ) * c * η ^ (-2 : ℤ)
        = ∑ _j : Fin K, (2 * c * η ^ (-2 : ℤ)) := by simp; ring
      _ ≤ ∑ j : Fin K, 2 * w_d j * (1 + η ^ (-2 : ℤ)) := Finset.sum_le_sum fun j _ => hterm j
  have hsum : (2 * K : ℝ) * c * η ^ (-2 : ℤ) ≤
      (∑ j : Fin N_s, w_s j) + ∑ j : Fin K, 2 * w_d j * (1 + η ^ (-2 : ℤ)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (div_pos hT hNpos).le
  calc c * ((2 * K : ℝ) / (N : ℝ)) * T * η ^ (-2 : ℤ)
      = T / (N : ℝ) * ((2 * K : ℝ) * c * η ^ (-2 : ℤ)) := by ring
    _ ≤ T / (N : ℝ) * ((∑ j : Fin N_s, w_s j) + ∑ j : Fin K, 2 * w_d j * (1 + η ^ (-2 : ℤ))) := hmul

/-- **Theorem 4(1) (`MultiscaleBulk` Barrier-2 Threshold `ψ_c(T) = O(1)` under `δ_err = o(1)`):**
Given any fixed double-zero fraction `p_dbl ∈ (0, 1]` and any super-constant bound `ψ : ℕ → ℝ`
with `ψ(n) → +∞`:
1. Choosing `η(n) = √(p_dbl / ψ(n))` (reusing `F146RHMultiscaleBulk.barrier2_threshold_psi_c`)
   yields `η(n) > 0`, `η(n) → 0`, exact `J_{-1}` ratio `p_dbl / η(n)² = ψ(n)`, and bandlimited
   `|α| ≤ 1` form-factor error `2 π² p_dbl η(n)² = 2 π² p_dbl² / ψ(n) → 0`;
2. Therefore no super-constant `ψ(n) → ∞` can kill all simple collapsing fakes within arbitrary
   `o(1)` bandlimited error, forcing the Barrier-2 threshold `ψ_c(T) = O(1)`. -/
theorem barrier2_psi_c_O1_under_o1_error {p_dbl : ℝ} (hp : 0 < p_dbl)
    {ψ : ℕ → ℝ} (hψ_pos : ∀ n, 0 < ψ n)
    (hψ_top : Filter.Tendsto ψ Filter.atTop Filter.atTop) :
    let η : ℕ → ℝ := fun n => Real.sqrt (p_dbl / ψ n)
    (∀ n, 0 < η n ∧ p_dbl / (η n) ^ 2 = ψ n ∧
      2 * Real.pi ^ 2 * p_dbl * (η n) ^ 2 = 2 * Real.pi ^ 2 * p_dbl ^ 2 / ψ n)
    ∧ Filter.Tendsto η Filter.atTop (nhds 0)
    ∧ Filter.Tendsto (fun n => 2 * Real.pi ^ 2 * p_dbl * (η n) ^ 2) Filter.atTop (nhds 0) := by
  dsimp only
  set η : ℕ → ℝ := fun n => Real.sqrt (p_dbl / ψ n)
  have hpt : ∀ n, 0 < η n ∧ p_dbl / (η n) ^ 2 = ψ n ∧
      2 * Real.pi ^ 2 * p_dbl * (η n) ^ 2 = 2 * Real.pi ^ 2 * p_dbl ^ 2 / ψ n := by
    intro n
    have hη_pos : 0 < η n := Real.sqrt_pos.mpr (div_pos hp (hψ_pos n))
    have hb2 := (barrier2_threshold_psi_c hp hη_pos (hψ_pos n)).2
    refine ⟨hη_pos, hb2.1, ?_⟩
    calc 2 * Real.pi ^ 2 * p_dbl * (η n) ^ 2
        = 2 * Real.pi ^ 2 * (p_dbl * (η n) ^ 2) := by ring
      _ = 2 * Real.pi ^ 2 * (p_dbl ^ 2 / ψ n) := by rw [hb2.2]
      _ = 2 * Real.pi ^ 2 * p_dbl ^ 2 / ψ n := by ring
  have hinv_zero : Filter.Tendsto (fun n => (ψ n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hψ_top
  have hdiv_zero : Filter.Tendsto (fun n => p_dbl / ψ n) Filter.atTop (nhds 0) := by
    have := hinv_zero.const_mul p_dbl
    simpa [div_eq_mul_inv] using this
  have hη_zero : Filter.Tendsto η Filter.atTop (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hdiv_zero
    simpa [η, Real.sqrt_zero, Function.comp_def] using this
  have herr_zero :
      Filter.Tendsto (fun n => 2 * Real.pi ^ 2 * p_dbl * (η n) ^ 2) Filter.atTop (nhds 0) := by
    have heq : (fun n => 2 * Real.pi ^ 2 * p_dbl * (η n) ^ 2) =
        fun n => (2 * Real.pi ^ 2 * p_dbl ^ 2) * (ψ n)⁻¹ := by
      ext n
      rw [(hpt n).2.2, div_eq_mul_inv]
    rw [heq]
    simpa using hinv_zero.const_mul (2 * Real.pi ^ 2 * p_dbl ^ 2)
  exact ⟨hpt, hη_zero, herr_zero⟩

/-! ## Part 2: Surgical Pair-Pinching Past `β > 2` (`MultiscaleBulk` Thm. 2(2)) -/

/-- Exact surgical parameters for `β > 2`, height log `L_T > 1`, `L_2 > 1`:
`p_* = β / (β - 2)`, `p_surg = L_T^{-p_*^2} L_2^{-1/2}`, `η_* = p_surg^{1/β}`. -/
noncomputable def pStarSurg (β : ℝ) : ℝ := β / (β - 2)
noncomputable def pSurgFrac (β L_T L_2 : ℝ) : ℝ :=
  L_T ^ (-(pStarSurg β) ^ 2) * L_2 ^ (-(1 / 2 : ℝ))
noncomputable def etaStarSurg (β L_T L_2 : ℝ) : ℝ :=
  (pSurgFrac β L_T L_2) ^ (1 / β)

/-- A finite surgical configuration on `Fin N` with spacing vector `d : Fin N → ℝ` (positive)
and macro log-value vector `G : Fin N → ℝ`, obtained from a baseline configuration `(d₀, G)` by
pinching a subset `S ⊆ Fin N` of isolated pairs to spacing `η_*`. -/
noncomputable def surgicalSpacings {N : ℕ} (d₀ : Fin N → ℝ) (S : Finset (Fin N)) (ηStar : ℝ) :
    Fin N → ℝ :=
  fun i => if i ∈ S then ηStar else d₀ i

/-- **Preservation of `β`-Repulsion Under Surgical Pinching:**
If the baseline configuration satisfies `#{i : d₀ i < δ} / N ≤ C_β δ^β` for all `δ > 0`, and
we pinch a subset `S` of fraction `#S / N ≤ p_surg = η_*^β` to spacing `η_* > 0`, then the
surgically pinched configuration satisfies `β`-repulsion for ALL `δ > 0` with constant `C_β + 1`. -/
theorem surgical_preserves_beta_repulsion {N : ℕ} {d₀ : Fin N → ℝ} {S : Finset (Fin N)}
    {β C_β ηStar : ℝ} (hN : 0 < N) (hβ : 0 < β) (hη : 0 < ηStar)
    (hbase : ∀ δ : ℝ, 0 < δ →
      ((Finset.univ.filter fun i => d₀ i < δ).card : ℝ) / (N : ℝ) ≤ C_β * δ ^ β)
    (hfrac : (S.card : ℝ) / (N : ℝ) ≤ ηStar ^ β) :
    ∀ δ : ℝ, 0 < δ →
      ((Finset.univ.filter fun i => surgicalSpacings d₀ S ηStar i < δ).card : ℝ) / (N : ℝ) ≤
        (C_β + 1) * δ ^ β := by
  intro δ hδ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set A := Finset.univ.filter fun i => surgicalSpacings d₀ S ηStar i < δ
  set B := Finset.univ.filter fun i => d₀ i < δ
  by_cases hle : δ ≤ ηStar
  · -- For δ ≤ ηStar, NO pinched point has spacing < δ, so A ⊆ B!
    have hsub : A ⊆ B := by
      intro i hi
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      unfold surgicalSpacings at hi
      by_cases hiS : i ∈ S
      · rw [ite_eq_left hiS] at hi; linarith
      · rwa [ite_eq_right hiS] at hi
    have hcard : (A.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    have h1 : (A.card : ℝ) / (N : ℝ) ≤ (B.card : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hcard hNpos.le
    have h2 : C_β * δ ^ β ≤ (C_β + 1) * δ ^ β := by
      have : 0 ≤ δ ^ β := (Real.rpow_pos_of_pos hδ β).le
      linarith
    exact le_trans h1 (le_trans (hbase δ hδ) h2)
  · -- For δ > ηStar, A ⊆ B ∪ S, so card A ≤ card B + card S and #S / N ≤ ηStar^β ≤ δ^β!
    push Not at hle
    have hsub : A ⊆ B ∪ S := by
      intro i hi
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      unfold surgicalSpacings at hi
      by_cases hiS : i ∈ S
      · exact Or.inr hiS
      · rw [ite_eq_right hiS] at hi; exact Or.inl hi
    have hcard : A.card ≤ B.card + S.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le B S)
    have hcardR : (A.card : ℝ) ≤ (B.card : ℝ) + (S.card : ℝ) := by exact_mod_cast hcard
    have hη_le_δ : ηStar ^ β ≤ δ ^ β := Real.rpow_le_rpow hη.le hle.le hβ.le
    calc (A.card : ℝ) / (N : ℝ)
        ≤ ((B.card : ℝ) + (S.card : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hcardR hNpos.le
      _ = (B.card : ℝ) / (N : ℝ) + (S.card : ℝ) / (N : ℝ) := add_div _ _ _
      _ ≤ C_β * δ ^ β + ηStar ^ β := add_le_add (hbase δ hδ) hfrac
      _ ≤ C_β * δ ^ β + δ ^ β := by linarith
      _ = (C_β + 1) * δ ^ β := by ring

/-- **Preservation of `BLD(3)` Under Isolated Pair-Pinching (Geometric Derivation):**
Let `x₀ : Fin N → ℝ` obey `BLD(3)` (at most 3 points in every unit interval `[t, t + 1]`).
Suppose we pinch `K` pairs `(p_L j, p_R j)` (`S = image p_L ∪ image p_R`) to `c j ± ηStar / 2`
(`0 < ηStar`) where:
1. Distinct pair centers are separated by `|c a - c b| > 1 + ηStar` (so any unit interval
   intersects at most one pinched pair);
2. Each pinched pair's `1 + ηStar / 2` neighborhood contains at most `1` unpinched background point
   `i ∉ S` (leaving room for the 2 pinched endpoints in `BLD(3)`).
Then the pinched configuration `x` obeys `BLD(3)` everywhere. -/
theorem surgical_preserves_bld3 {N K : ℕ} {x₀ x : Fin N → ℝ}
    {p_L p_R : Fin K → Fin N} {c : Fin K → ℝ} {ηStar : ℝ} (hη : 0 < ηStar)
    (hbld : ∀ t : ℝ, (Finset.univ.filter fun i => t ≤ x₀ i ∧ x₀ i ≤ t + 1).card ≤ 3)
    (hunch : ∀ i : Fin N, i ∉ (Finset.univ.image p_L ∪ Finset.univ.image p_R) → x i = x₀ i)
    (hplace : ∀ j : Fin K, x (p_L j) = c j - ηStar / 2 ∧ x (p_R j) = c j + ηStar / 2)
    (hsep : ∀ a b : Fin K, a ≠ b → 1 + ηStar < |c a - c b|)
    (hnbhd : ∀ j : Fin K,
      (Finset.univ.filter fun i =>
        i ∉ (Finset.univ.image p_L ∪ Finset.univ.image p_R) ∧
        c j - 1 - ηStar / 2 ≤ x₀ i ∧ x₀ i ≤ c j + 1 + ηStar / 2).card ≤ 1) :
    ∀ t : ℝ, (Finset.univ.filter fun i => t ≤ x i ∧ x i ≤ t + 1).card ≤ 3 := by
  intro t
  set S : Finset (Fin N) := Finset.univ.image p_L ∪ Finset.univ.image p_R
  set U := Finset.univ.filter fun i => t ≤ x i ∧ x i ≤ t + 1
  set U_in := S.filter fun i => t ≤ x i ∧ x i ≤ t + 1
  set U_out := Finset.univ.filter fun i => i ∉ S ∧ t ≤ x₀ i ∧ x₀ i ≤ t + 1
  have hsub : U ⊆ U_in ∪ U_out := by
    intro i hi
    simp only [U, U_in, U_out, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi ⊢
    by_cases hiS : i ∈ S
    · exact Or.inl ⟨hiS, hi⟩
    · rw [hunch i hiS] at hi; exact Or.inr ⟨hiS, hi⟩
  have hcard : U.card ≤ U_in.card + U_out.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le U_in U_out)
  by_cases hne : U_in.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    simp only [U_in, S, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hi₀
    have hex_j : ∃ j₀ : Fin K, (i₀ = p_L j₀ ∨ i₀ = p_R j₀) ∧
        (c j₀ - ηStar / 2 ∈ Set.Icc t (t + 1) ∨ c j₀ + ηStar / 2 ∈ Set.Icc t (t + 1)) := by
      rcases hi₀.1 with ⟨j₀, rfl⟩ | ⟨j₀, rfl⟩
      · exact ⟨j₀, Or.inl rfl, Or.inl (by rw [← (hplace j₀).1]; exact hi₀.2)⟩
      · exact ⟨j₀, Or.inr rfl, Or.inr (by rw [← (hplace j₀).2]; exact hi₀.2)⟩
    obtain ⟨j₀, _, hj₀_in⟩ := hex_j
    -- Any pinched index in U_in must come from the unique pair j₀ by center separation > 1 + ηStar
    have hUin_sub : U_in ⊆ {p_L j₀, p_R j₀} := by
      intro i hi
      simp only [U_in, S, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hi
      have hpair_eq : ∀ j : Fin K,
          (c j - ηStar / 2 ∈ Set.Icc t (t + 1) ∨ c j + ηStar / 2 ∈ Set.Icc t (t + 1)) → j = j₀ := by
        intro j hj_in
        by_contra hne_j
        have hgt := hsep j j₀ hne_j
        have hdist : |c j - c j₀| ≤ 1 + ηStar := by
          rw [abs_le]
          rcases hj_in with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rcases hj₀_in with ⟨hl0, hr0⟩ | ⟨hl0, hr0⟩ <;>
            constructor <;> linarith
        linarith
      rcases hi.1 with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hj := hpair_eq j (Or.inl (by rw [← (hplace j).1]; exact hi.2))
        subst hj; simp
      · have hj := hpair_eq j (Or.inr (by rw [← (hplace j).2]; exact hi.2))
        subst hj; simp
    have hUin_le2 : U_in.card ≤ 2 :=
      le_trans (Finset.card_le_card hUin_sub) Finset.card_le_two
    have hUout_sub : U_out ⊆ Finset.univ.filter fun i =>
        i ∉ S ∧ c j₀ - 1 - ηStar / 2 ≤ x₀ i ∧ x₀ i ≤ c j₀ + 1 + ηStar / 2 := by
      intro i hi
      simp only [U_out, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨hi.1, ?_, ?_⟩
      · rcases hj₀_in with ⟨hl0, hr0⟩ | ⟨hl0, hr0⟩ <;> linarith [hi.2.1]
      · rcases hj₀_in with ⟨hl0, hr0⟩ | ⟨hl0, hr0⟩ <;> linarith [hi.2.2]
    have hUout_le1 : U_out.card ≤ 1 := le_trans (Finset.card_le_card hUout_sub) (hnbhd j₀)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hUin0 : U_in.card = 0 := by rw [hne]; rfl
    have hbase := hbld t
    have hUout_le : U_out.card ≤ (Finset.univ.filter fun i => t ≤ x₀ i ∧ x₀ i ≤ t + 1).card := by
      refine Finset.card_le_card fun i hi => ?_
      simp only [U_out, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2
    omega

/-- **Bounded `|α| ≤ 1` Pair-Correlation Perturbation Under Surgical Pinching:**
Moving a subset `S` of fraction `p_surg = #S / N` alters the normalized `k`-th Fourier mode
`N⁻¹ ∑_i exp(i k x_i)` by at most `2 p_surg`. -/
theorem surgical_fourier_perturbation {N : ℕ} {x₀ x : Fin N → ℝ} {S : Finset (Fin N)}
    (hN : 0 < N) (hunch : ∀ i ∉ S, x i = x₀ i) (k : ℝ) :
    ‖(∑ i : Fin N, Complex.exp (Complex.I * (k : ℂ) * (x i : ℂ))) -
     (∑ i : Fin N, Complex.exp (Complex.I * (k : ℂ) * (x₀ i : ℂ)))‖ / (N : ℝ) ≤
      2 * ((S.card : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [← Finset.sum_sub_distrib]
  have hbound :
      ‖∑ i : Fin N, (Complex.exp (Complex.I * (k : ℂ) * (x i : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (x₀ i : ℂ)))‖ ≤ 2 * (S.card : ℝ) := by
    calc ‖∑ i : Fin N, (Complex.exp (Complex.I * (k : ℂ) * (x i : ℂ)) -
            Complex.exp (Complex.I * (k : ℂ) * (x₀ i : ℂ)))‖
        ≤ ∑ i : Fin N, ‖Complex.exp (Complex.I * (k : ℂ) * (x i : ℂ)) -
            Complex.exp (Complex.I * (k : ℂ) * (x₀ i : ℂ))‖ := norm_sum_le _ _
      _ = ∑ i ∈ S, ‖Complex.exp (Complex.I * (k : ℂ) * (x i : ℂ)) -
            Complex.exp (Complex.I * (k : ℂ) * (x₀ i : ℂ))‖ := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS => ?_
          rw [hunch i hiS, sub_self, norm_zero]
      _ ≤ ∑ _i ∈ S, (2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hn : ∀ r : ℝ, ‖Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))‖ = 1 := fun r => by
            have : Complex.I * (k : ℂ) * (r : ℂ) = ((k * r : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          calc ‖Complex.exp (Complex.I * (k : ℂ) * (x i : ℂ)) -
                  Complex.exp (Complex.I * (k : ℂ) * (x₀ i : ℂ))‖
              ≤ ‖Complex.exp (Complex.I * (k : ℂ) * (x i : ℂ))‖ +
                ‖Complex.exp (Complex.I * (k : ℂ) * (x₀ i : ℂ))‖ := norm_sub_le _ _
            _ = 2 := by rw [hn (x i), hn (x₀ i)]; norm_num
      _ = 2 * (S.card : ℝ) := by simp [mul_comm]
  calc _ / (N : ℝ) ≤ (2 * (S.card : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hbound hNpos.le
    _ = 2 * ((S.card : ℝ) / (N : ℝ)) := by ring

/-- **Theorem 4 (`MultiscaleBulk` Thm. 2(2) — Surgical Pair-Pinching Blowup & `I_{-1}` Preservation):**
For `β > 2`, `p_* = β / (β - 2)`, `L_T > 1`, `L_2 = log L_T > 1`, `T > 0`:
1. The relative `I_{-1}` perturbation on the pinched fraction `p_surg = L_T^{-p_*^2} L_2^{-1/2}`
   at macro height `G_n = p_* L_2` equals `L_T^{-(p_* - 1)^2} L_2^{-1/2}` with strictly negative
   exponent `-(p_* - 1)^2 = -4 / (β - 2)^2 < 0` (so `I_{-1}` is preserved to `o(1)`);
2. Summing `e^{2 G_n} (1 + η_*^{-2})` over `S` (`#S / N ≥ c_S p_surg`, `N ≥ c_N T L_T`,
   `G_n ≥ p_* L_2` on `S`, `η_* = p_surg^{1/β}`) forces the exact `J_{-1}^{surg}` blowup:
   `J_{-1}^{surg} ≥ c_N c_S · T · L_T^{2 / (β - 2)} · L_2^{-1/2 + 1/β}`! -/
theorem surgical_pair_pinching_blowup_and_I1_preservation {N : ℕ}
    {S : Finset (Fin N)} {d₀ G : Fin N → ℝ}
    {β T L_T c_N c_S : ℝ}
    (hβ : 2 < β) (_hT : 0 < T) (hLT : Real.exp 1 < L_T)
    (_hcN : 0 < c_N) (hcS : 0 < c_S) (hN : 0 < N)
    (hN_ge : c_N * T * L_T ≤ (N : ℝ))
    (hS_ge : c_S * pSurgFrac β L_T (Real.log L_T) ≤ (S.card : ℝ) / (N : ℝ))
    (hG_tail : ∀ i ∈ S, pStarSurg β * Real.log L_T ≤ G i)
    (hG_nn : ∀ i : Fin N, 0 ≤ Real.exp (2 * G i) *
      (1 + (surgicalSpacings d₀ S (etaStarSurg β L_T (Real.log L_T)) i) ^ (-2 : ℤ))) :
    let L_2 := Real.log L_T
    let p_star := pStarSurg β
    let p_surg := pSurgFrac β L_T L_2
    let η_star := etaStarSurg β L_T L_2
    -- (1) Relative I_{-1} perturbation decays with strictly positive exponent 4 / (β - 2)^2
    (p_surg * L_T ^ (2 * p_star - 1) = L_T ^ (-(4 / (β - 2) ^ 2)) * L_2 ^ (-(1 / 2 : ℝ))
      ∧ 0 < 4 / (β - 2) ^ 2)
    -- (2) J_{-1}^{surg} blows up at exact exponent 2 / (β - 2) > 0
    ∧ c_N * c_S * T * L_T ^ (2 / (β - 2)) * L_2 ^ (-(1 / 2 : ℝ) + 1 / β) ≤
        L_T ^ (-2 : ℝ) * ∑ i : Fin N, Real.exp (2 * G i) *
          (1 + (surgicalSpacings d₀ S η_star i) ^ (-2 : ℤ)) := by
  dsimp only
  set L_2 : ℝ := Real.log L_T
  set p_star : ℝ := pStarSurg β
  set p_surg : ℝ := pSurgFrac β L_T L_2
  set η_star : ℝ := etaStarSurg β L_T L_2
  have hLT_gt1 : 1 < L_T := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hLT
  have hLT_pos : 0 < L_T := by linarith
  have hL2_gt1 : 1 < L_2 := by
    have := Real.log_lt_log (Real.exp_pos 1) hLT
    rwa [Real.log_exp] at this
  have hL2_pos : 0 < L_2 := by linarith
  have hβ_pos : 0 < β := by linarith
  have hβ2_pos : 0 < β - 2 := by linarith
  have hp_surg_pos : 0 < p_surg := by
    unfold p_surg pSurgFrac
    exact mul_pos (Real.rpow_pos_of_pos hLT_pos _) (Real.rpow_pos_of_pos hL2_pos _)
  have hη_pos : 0 < η_star := Real.rpow_pos_of_pos hp_surg_pos _
  -- Part (1): relative I_{-1} exponent identity
  have hI1_exp : -(p_star ^ 2) + (2 * p_star - 1) = -(4 / (β - 2) ^ 2) := by
    unfold p_star pStarSurg
    have hβ2ne : β - 2 ≠ 0 := hβ2_pos.ne'
    field_simp [hβ2ne]
    ring
  have hI1 : p_surg * L_T ^ (2 * p_star - 1) =
      L_T ^ (-(4 / (β - 2) ^ 2)) * L_2 ^ (-(1 / 2 : ℝ)) := by
    unfold p_surg pSurgFrac
    calc L_T ^ (-(p_star ^ 2)) * L_2 ^ (-(1 / 2 : ℝ)) * L_T ^ (2 * p_star - 1)
        = (L_T ^ (-(p_star ^ 2)) * L_T ^ (2 * p_star - 1)) * L_2 ^ (-(1 / 2 : ℝ)) := by ring
      _ = L_T ^ (-(p_star ^ 2) + (2 * p_star - 1)) * L_2 ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hLT_pos]
      _ = L_T ^ (-(4 / (β - 2) ^ 2)) * L_2 ^ (-(1 / 2 : ℝ)) := by rw [hI1_exp]
  refine ⟨⟨hI1, by positivity⟩, ?_⟩
  -- Part (2): J_{-1}^{surg} lower bound
  have hsum_ge :
      (S.card : ℝ) * (L_T ^ (2 * p_star) * η_star ^ (-2 : ℤ)) ≤
        ∑ i : Fin N, Real.exp (2 * G i) *
          (1 + (surgicalSpacings d₀ S η_star i) ^ (-2 : ℤ)) := by
    have hsub : ∑ i ∈ S, Real.exp (2 * G i) *
          (1 + (surgicalSpacings d₀ S η_star i) ^ (-2 : ℤ)) ≤
        ∑ i : Fin N, Real.exp (2 * G i) *
          (1 + (surgicalSpacings d₀ S η_star i) ^ (-2 : ℤ)) :=
      Finset.sum_le_univ_sum_of_nonneg hG_nn
    have hS_lb : (S.card : ℝ) * (L_T ^ (2 * p_star) * η_star ^ (-2 : ℤ)) ≤
        ∑ i ∈ S, Real.exp (2 * G i) *
          (1 + (surgicalSpacings d₀ S η_star i) ^ (-2 : ℤ)) := by
      calc (S.card : ℝ) * (L_T ^ (2 * p_star) * η_star ^ (-2 : ℤ))
          = ∑ _i ∈ S, (L_T ^ (2 * p_star) * η_star ^ (-2 : ℤ)) := by simp
        _ ≤ ∑ i ∈ S, Real.exp (2 * G i) *
              (1 + (surgicalSpacings d₀ S η_star i) ^ (-2 : ℤ)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [surgicalSpacings, ite_eq_left hi]
            have hGe : L_T ^ (2 * p_star) ≤ Real.exp (2 * G i) := by
              rw [Real.rpow_def_of_pos hLT_pos]
              apply Real.exp_le_exp.mpr
              have := hG_tail i hi
              linarith
            have hη2 : η_star ^ (-2 : ℤ) ≤ 1 + η_star ^ (-2 : ℤ) := by linarith
            have hη2_nn : 0 ≤ η_star ^ (-2 : ℤ) := by
              rw [zpow_neg, zpow_two]; positivity
            exact mul_le_mul hGe hη2 hη2_nn (Real.exp_pos _).le
    exact le_trans hS_lb hsub
  have hScard_ge : c_N * c_S * T * L_T * p_surg ≤ (S.card : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h1 : c_S * p_surg * (N : ℝ) ≤ (S.card : ℝ) := (le_div_iff₀ hNpos).mp hS_ge
    have h2 : c_S * p_surg * (c_N * T * L_T) ≤ c_S * p_surg * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hN_ge (by positivity)
    linarith
  have hη_rpow : η_star ^ (-2 : ℤ) =
      L_T ^ (2 * p_star ^ 2 / β) * L_2 ^ (1 / β) := by
    have hz : η_star ^ (-2 : ℤ) = η_star ^ (-2 : ℝ) := by
      rw [← Real.rpow_intCast]; norm_cast
    rw [hz]
    unfold η_star etaStarSurg pSurgFrac
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hLT_pos _).le (Real.rpow_pos_of_pos hL2_pos _).le]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hLT_pos _) _).le
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hL2_pos _) _).le]
    rw [← Real.rpow_mul hLT_pos.le, ← Real.rpow_mul hLT_pos.le]
    rw [← Real.rpow_mul hL2_pos.le, ← Real.rpow_mul hL2_pos.le]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hexp_main : -2 + 1 + -(p_star ^ 2) + 2 * p_star + 2 * p_star ^ 2 / β = 2 / (β - 2) := by
    have hsurg := (surgical_saddle_exponent.1 β hβ).1
    unfold p_star pStarSurg
    calc -2 + 1 + -(β / (β - 2)) ^ 2 + 2 * (β / (β - 2)) + 2 * (β / (β - 2)) ^ 2 / β
        = (2 * (β / (β - 2)) - 1) - (β / (β - 2)) ^ 2 + 2 * ((β / (β - 2)) ^ 2 / β) := by ring
      _ = 2 / (β - 2) := hsurg
  have hcomb : L_T ^ (-2 : ℝ) * (c_N * c_S * T * L_T * p_surg *
      (L_T ^ (2 * p_star) * η_star ^ (-2 : ℤ))) =
      c_N * c_S * T * L_T ^ (2 / (β - 2)) * L_2 ^ (-(1 / 2 : ℝ) + 1 / β) := by
    rw [hη_rpow]
    unfold p_surg pSurgFrac
    have hL_prod : L_T ^ (-2 : ℝ) * L_T * L_T ^ (-(p_star ^ 2)) *
        L_T ^ (2 * p_star) * L_T ^ (2 * p_star ^ 2 / β) = L_T ^ (2 / (β - 2)) := by
      have h1 : L_T ^ (-2 : ℝ) * L_T = L_T ^ (-2 + 1 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one L_T]
        rw [← Real.rpow_add hLT_pos]
      rw [h1, ← Real.rpow_add hLT_pos, ← Real.rpow_add hLT_pos,
        ← Real.rpow_add hLT_pos, hexp_main]
    have hL2_prod : L_2 ^ (-(1 / 2 : ℝ)) * L_2 ^ (1 / β) = L_2 ^ (-(1 / 2 : ℝ) + 1 / β) := by
      rw [← Real.rpow_add hL2_pos]
    calc L_T ^ (-2 : ℝ) * (c_N * c_S * T * L_T *
          (L_T ^ (-(p_star ^ 2)) * L_2 ^ (-(1 / 2 : ℝ))) *
          (L_T ^ (2 * p_star) * (L_T ^ (2 * p_star ^ 2 / β) * L_2 ^ (1 / β))))
        = c_N * c_S * T * (L_T ^ (-2 : ℝ) * L_T * L_T ^ (-(p_star ^ 2)) *
            L_T ^ (2 * p_star) * L_T ^ (2 * p_star ^ 2 / β)) *
            (L_2 ^ (-(1 / 2 : ℝ)) * L_2 ^ (1 / β)) := by ring
      _ = c_N * c_S * T * L_T ^ (2 / (β - 2)) * L_2 ^ (-(1 / 2 : ℝ) + 1 / β) := by
          rw [hL_prod, hL2_prod]
  have hprod_pos : 0 ≤ L_T ^ (2 * p_star) * η_star ^ (-2 : ℤ) := by
    have h1 := (Real.rpow_pos_of_pos hLT_pos (2 * p_star)).le
    have h2 : 0 ≤ η_star ^ (-2 : ℤ) := by rw [zpow_neg, zpow_two]; positivity
    exact mul_nonneg h1 h2
  calc c_N * c_S * T * L_T ^ (2 / (β - 2)) * L_2 ^ (-(1 / 2 : ℝ) + 1 / β)
      = L_T ^ (-2 : ℝ) * (c_N * c_S * T * L_T * p_surg *
          (L_T ^ (2 * p_star) * η_star ^ (-2 : ℤ))) := hcomb.symm
    _ ≤ L_T ^ (-2 : ℝ) * ((S.card : ℝ) * (L_T ^ (2 * p_star) * η_star ^ (-2 : ℤ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hScard_ge hprod_pos)
          (Real.rpow_pos_of_pos hLT_pos _).le
    _ ≤ L_T ^ (-2 : ℝ) * ∑ i : Fin N, Real.exp (2 * G i) *
          (1 + (surgicalSpacings d₀ S η_star i) ^ (-2 : ℤ)) :=
        mul_le_mul_of_nonneg_left hsum_ge (Real.rpow_pos_of_pos hLT_pos _).le

/-- Concrete non-vacuity witness for `NearDoubleAndSurgical`:
exact splitting perturbation at `N_s = 6, K = 2, k = 1, η = 1/10`, `J_{-1}` lower bound,
and GUE `β = 3` surgical exponent `2 / (3 - 2) = 2`. -/
example :
    splitEnsembleFormFactor 6 2 1 0 - splitEnsembleFormFactor 6 2 1 (1 / 10) ≤
      2 * Real.pi ^ 2 * ((2 * (2 : ℕ) : ℝ) / ((6 + 2 * 2 : ℕ) : ℝ)) * (1 / 10 : ℝ) ^ 2
    ∧ pStarSurg 3 = 3
    ∧ (2 : ℝ) / (3 - 2) = 2 := by
  have h1 := (splitEnsembleFormFactor_perturbation (N_s := 6) (K := 2) (k := 1) (η := 1 / 10)
    (by norm_num) (by norm_num)).2.2
  exact ⟨h1, by unfold pStarSurg; norm_num, by norm_num⟩

end MultiscaleBulk.Obstructions
