/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaSeamCBlocks
import MultiscaleBulk.OptB2Closure.OptLambdaSeamBBlocks

/-!
# Paper B2-5 v2.0.0 — General-`k` Optimal-`λ_*` Seam (c) Case B Bin Engine (`OptLambdaSeamCCaseB`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, standard axioms only) single-bin Case B engine
for Seam (c) (`B_k * L_2 T ≤ V ≤ V0 C0' T`, `‖P_1‖ ≤ V / 2`, slice `u = V / 2 - m`, `W = V / 2 + m`),
combining `opt_lambda_main_gap_le` with all five blocks in `OptLambdaSeamCBlocks` to prove
`(2 k) * exp(2 k V) * P_disc_sub T S {V < W_δ ∧ u - 1 ≤ Re P_1 ∧ ‖P_1‖ ≤ V / 2} ≤ (ε / (4 L_2^4)) * δ^{-k²}`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open HardGapBarrier1
open MicroWindow
open MicroWindow.SeamC
  (W_delta L_delta P_disc E_disc P_x Q_sq_x P_1 c_prime c_primeSq Z_lam Z_lam_nonneg
   Z_lam_anti Z_lam_le_log_one_add_inv primeSet primeIoc x0 beta0 V0
   Q_0_mid_base Q_r_base sum_inv_sq_Ico_le_two P_disc_mono P_disc_union_le)

namespace MultiscaleBulk.OptB2Closure

noncomputable section

private lemma case_b_bin_split {T X_tilt W' δ δ₁ V u w : ℝ} {M : ℕ} {S : Set ℂ}
    (hX : 1 < X_tilt) (hW' : 0 < W') (hM2 : 2 ≤ M) (hw : 2 ≤ w)
    (hx0_2 : 2 ≤ x0 T) (hx0_y1 : x0 T ≤ X_tilt ^ ((1 : ℝ) / W'))
    (hx0_sq : x0 T ≤ Real.sqrt (X_tilt ^ ((M : ℝ) / W')))
    (hgap : ∀ ρ₀ ∈ S, T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
      W_delta δ ρ₀.im ≤ (P_x (X_tilt ^ ((M : ℝ) / W')) δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I) +
        Q_sq_x (X_tilt ^ ((M : ℝ) / W')) δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)).re + (V - u) - 2 * w) :
    let x := X_tilt ^ ((M : ℝ) / W')
    P_disc_sub T S {t | V < W_delta δ t ∧ u - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
        (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤ u ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ≤
      P_disc T {t | w / 4 < ‖∑ p ∈ primeSet (x0 T), (c_prime x δ₁ p - c_prime (x0 T) δ p) *
          (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} +
      P_disc T {t | w / 4 < ‖∑ p ∈ primeSet (x0 T), c_primeSq x δ₁ p *
          ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} +
      P_disc T {t | w / 4 < ‖∑ p ∈ primeIoc (x0 T) (Real.sqrt x), c_primeSq x δ₁ p *
          ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} +
      P_disc T {t | u - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
          ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
          w / 4 < ‖Q_0_mid_base T X_tilt x W' δ₁ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} +
      P_disc T {t | u - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
          ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
          ∃ r ∈ Finset.Ico 1 M, w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) <
            ‖Q_r_base X_tilt x W' δ₁ r (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} := by
  intro x
  set E₁ : Set ℝ := {t | w / 4 < ‖∑ p ∈ primeSet (x0 T), (c_prime x δ₁ p - c_prime (x0 T) δ p) * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖}
  set E₂ : Set ℝ := {t | w / 4 < ‖∑ p ∈ primeSet (x0 T), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖}
  set E₃ : Set ℝ := {t | w / 4 < ‖∑ p ∈ primeIoc (x0 T) (Real.sqrt x), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖}
  set E₄ : Set ℝ := {t | u - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧ ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
      w / 4 < ‖Q_0_mid_base T X_tilt x W' δ₁ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖}
  set E₅ : Set ℝ := {t | u - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧ ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
      ∃ r ∈ Finset.Ico 1 M, w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) < ‖Q_r_base X_tilt x W' δ₁ r (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖}
  have hsub : P_disc_sub T S {t | V < W_delta δ t ∧ u - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
        (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤ u ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ≤
      P_disc T (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅) := by
    unfold P_disc_sub P_disc
    by_cases hN0 : Zeta23.Ncount T (2 * T) = 0
    · simp [hN0]
    · have hNp : (0 : ℝ) < (Zeta23.Ncount T (2 * T) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_)
        fun _ _ _ => Nat.cast_nonneg _) hNp.le
      simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hρ ⊢
      obtain ⟨hZ, hS, hWgt, hu_lo, hu_hi, hP_le⟩ := hρ
      refine ⟨hZ, ?_⟩
      have hmem := ((Zeta23.zerosIn_finite T (2 * T)).mem_toFinset.mp hZ).2
      have hgp := hgap ρ hS hmem.1.le hmem.2
      set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I
      have hre_gt : (3 / 2 : ℝ) * w < (P_x x δ₁ s - P_1 T δ s + Q_sq_x x δ₁ s).re := by
        dsimp only [x, s] at hgp ⊢; simp only [Complex.add_re, Complex.sub_re] at hgp ⊢; linarith only [hWgt, hgp, hu_hi, hw]
      have hP_split := P_x_sub_P_1_shifted_eq (δ := δ) (δ₁ := δ₁) hX hW' (by omega : 1 ≤ M) hx0_2 hx0_y1 s
      have hQ_split := Q_sq_x_split_x0 (x := x) (δ₁ := δ₁) hx0_2 hx0_sq s
      have hnorm_sum : (P_x x δ₁ s - P_1 T δ s + Q_sq_x x δ₁ s).re ≤
          ‖∑ p ∈ primeSet (x0 T), (c_prime x δ₁ p - c_prime (x0 T) δ p) * (p : ℂ) ^ (-s)‖ +
          ‖∑ p ∈ primeSet (x0 T), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ +
          ‖∑ p ∈ primeIoc (x0 T) (Real.sqrt x), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ +
          ‖Q_0_mid_base T X_tilt x W' δ₁ s‖ +
          ∑ r ∈ Finset.Ico 1 M, ‖Q_r_base X_tilt x W' δ₁ r s‖ := by
        rw [hP_split, hQ_split]
        simp only [Complex.add_re, Complex.re_sum]
        have h1 := Complex.re_le_norm (∑ p ∈ primeSet (x0 T), (c_prime x δ₁ p - c_prime (x0 T) δ p) * (p : ℂ) ^ (-s))
        have h2 := Complex.re_le_norm (∑ p ∈ primeSet (x0 T), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s))
        have h3 := Complex.re_le_norm (∑ p ∈ primeIoc (x0 T) (Real.sqrt x), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s))
        have h4 := Complex.re_le_norm (Q_0_mid_base T X_tilt x W' δ₁ s)
        have h5 : ∑ r ∈ Finset.Ico 1 M, (Q_r_base X_tilt x W' δ₁ r s).re ≤
            ∑ r ∈ Finset.Ico 1 M, ‖Q_r_base X_tilt x W' δ₁ r s‖ :=
          Finset.sum_le_sum fun r _ => Complex.re_le_norm _
        dsimp only [x] at h1 h2 h3 h4 h5 ⊢; simp only [Complex.re_sum] at h1 h2 h3; linarith only [h1, h2, h3, h4, h5]
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hnot
      have hn1 : ‖∑ p ∈ primeSet (x0 T), (c_prime x δ₁ p - c_prime (x0 T) δ p) * (p : ℂ) ^ (-s)‖ ≤ w / 4 := not_lt.mp h1
      have hn2 : ‖∑ p ∈ primeSet (x0 T), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ≤ w / 4 := not_lt.mp h2
      have hn3 : ‖∑ p ∈ primeIoc (x0 T) (Real.sqrt x), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ≤ w / 4 := not_lt.mp h3
      have hn4 : ‖Q_0_mid_base T X_tilt x W' δ₁ s‖ ≤ w / 4 := not_lt.mp fun hlt => h4 ⟨hu_lo, hP_le, hlt⟩
      have hn5 : ∑ r ∈ Finset.Ico 1 M, ‖Q_r_base X_tilt x W' δ₁ r s‖ ≤ w / 2 := by
        have hpt : ∀ r ∈ Finset.Ico 1 M, ‖Q_r_base X_tilt x W' δ₁ r s‖ ≤ w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) := fun r hr =>
          not_lt.mp fun hlt => h5 ⟨hu_lo, hP_le, r, hr, hlt⟩
        calc _ ≤ ∑ r ∈ Finset.Ico 1 M, w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) := Finset.sum_le_sum hpt
          _ = (w / 4) * ∑ r ∈ Finset.Ico 1 M, (1 : ℝ) / (((M - r : ℕ) : ℝ) ^ 2) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ (w / 4) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le_two M) (by linarith only [hw])
          _ = w / 2 := by ring
      linarith only [hre_gt, hnorm_sum, hn1, hn2, hn3, hn4, hn5]
  linarith only [hsub, P_disc_union_le T (E₁ ∪ E₂ ∪ E₃ ∪ E₄) E₅, P_disc_union_le T (E₁ ∪ E₂ ∪ E₃) E₄, P_disc_union_le T (E₁ ∪ E₂) E₃, P_disc_union_le T E₁ E₂]

set_option maxHeartbeats 800000 in
/-- **Single-Bin Seam (c) Case B Bound (`opt_seam_c_case_b_bin_le`):**
For any `V ∈ [60 L_2 T, (L_2 T)^2]` and `m ∈ [0, ⌊V⌋₊]`, bounds the tilted slice probability
`(2 k) exp(2 k V) P_disc_sub T S {V < W_δ ∧ u - 1 ≤ Re P_1 ≤ u ∧ ‖P_1‖ ≤ V / 2}` by `(ε / (4 (L_2 T)^4)) * (alpha0 T)^{-k²}`. -/
lemma opt_seam_c_case_b_bin_le {α_H A_H D_H k ε C_U C_v C_M C_t T V X_tilt ε_X : ℝ} {m : ℕ} {S : Set ℂ}
    (hRH : RiemannHypothesis) (hα1 : 1 < α_H) (hα2 : α_H ≤ 2) (hA : 0 < A_H) (hD : 0 ≤ D_H)
    (hk0 : 0 < k) (hk_le : k ≤ (α_H / (α_H - 1)) / 2) (hε : 0 < ε)
    (hCU_pos : 0 < C_U) (hCv_pos : 0 < C_v) (hCM1 : 1 ≤ C_M) (hCt1 : 1 ≤ C_t) (hT1000 : 1000 ≤ T) (hdom : HasPolyShiftDom T S α_H A_H D_H)
    (hL4_100 : 100 ≤ MicroWindow.SeamC.L_4 T) (hL4_big : 120000 ≤ MicroWindow.SeamC.L_4 T)
    (hL3_ge_L4_4 : 1000 * (MicroWindow.SeamC.L_4 T) ^ 4 ≤ MicroWindow.SeamC.L_3 T)
    (hL2_ge_L3_4 : 1000 * (MicroWindow.SeamC.L_3 T) ^ 4 ≤ MicroWindow.SeamC.L_2 T)
    (hL2_huge : (10 ^ 20 : ℝ) ≤ MicroWindow.SeamC.L_2 T) (hLT_ge_L2_35 : 1000 * (MicroWindow.SeamC.L_2 T) ^ 35 ≤ Real.log T)
    (hL3_expK : Real.exp (max (10 ^ 6 * (α_H / (α_H - 1)) * (225 * 3000 * (8 * (α_H / (α_H - 1) + 1) + 1)))
      (8 * (α_H / (α_H - 1)) * (C_opt_shift α_H A_H D_H + 10) + 100)) + 100 ≤ MicroWindow.SeamC.L_3 T)
    (hK_L3 : 1000 * ((α_H / (α_H - 1)) * (1 + (α_H * A_H) ^ (-(1 / α_H))) + C_U +
      (α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) + 10) +
      C_v + C_M + C_t + k + 1 / k + 1 / ε + Real.exp (2 * k + 2) + 100) ≤ MicroWindow.SeamC.L_3 T)
    (hδ_lb : 2 * Real.pi / MicroWindow.SeamC.L_T T ≤ alpha0 T) (hδ_half : alpha0 T ≤ 1 / 2)
    (hV_lo : 60 * MicroWindow.SeamC.L_2 T ≤ V) (hV_hi : V ≤ (MicroWindow.SeamC.L_2 T) ^ 2)
    (h2kV : 1 ≤ 2 * k * V) (hm_le : (m : ℝ) ≤ V)
    (hXtilt_gt1 : 1 < X_tilt) (hXtilt_leT : X_tilt ≤ T)
    (hXtilt_len : ((⌊x0 T⌋₊ ^ ⌊4 * k * V⌋₊ : ℕ) : ℝ) * X_tilt ≤ T / (MicroWindow.SeamC.L_T T) ^ 4)
    (hεX_nn : 0 ≤ ε_X) (hεX_small : ε_X ≤ 1 / (MicroWindow.SeamC.L_2 T) ^ 20)
    (hlogXtilt_lo : (1 - ε_X) * MultiscaleBulk.Bulk.L_T T ≤ Real.log X_tilt)
    (hexp_sigP1 : Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) (alpha0 T) p‖ ^ 2 / (p : ℝ)) ≤
      (alpha0 T) ^ (-(k ^ 2)) * Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2)))
    (hmaj : ∀ {x' : ℝ}, 2 ≤ x' → x' ≤ T →
      let β' := Real.log x' / MultiscaleBulk.Bulk.L_T T
      let b' := optBStar α_H A_H β'
      let δ' := (1 + b') * alpha0 T
      α_H * A_H * β' ≤ 1 → 2 * Real.pi * b' * β' ≤ 1 → (1 + b') * alpha0 T ≤ 3 / 2 →
      ∀ {ρ₀ : ℂ}, ρ₀ ∈ S → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
        W_delta (alpha0 T) ρ₀.im ≤
          (P_x x' δ' (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I) +
            Q_sq_x x' δ' (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)).re +
          ((α_H - 1) / α_H / β') * Real.log (1 / β') + C_opt_shift α_H A_H D_H / β' + C_U + 1)
    (hMomP : ∀ {S' : Finset ℕ}, (∀ p ∈ S', Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B → (∀ p ∈ S', p ≤ B) →
      ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ q : ℕ) : ℝ) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 →
      E_disc T (fun t => ‖∑ p ∈ S', coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S', ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q)
    (hMomSq : ∀ {S' : Finset ℕ}, (∀ p ∈ S', Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B → (∀ p ∈ S', p ≤ B) →
      ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ (2 * q) : ℕ) : ℝ) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 →
      E_disc T (fun t => ‖∑ p ∈ S', coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S', ‖coeff p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q)
    (hTilt : ∀ {Q : Finset ℕ}, (∀ p ∈ Q, Nat.Prime p) → Disjoint (primeSet (x0 T)) Q →
      ∀ {B_Q q : ℕ}, 1 ≤ B_Q → (∀ p ∈ Q, p ≤ B_Q) → ∀ coeff : ℕ → ℂ,
      ((⌊x0 T⌋₊ ^ ⌊4 * k * V⌋₊ * B_Q ^ q : ℕ) : ℝ) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 →
      E_disc T (fun t => ‖E1_hol_k k ⌊4 * k * V⌋₊ T (alpha0 T) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
          ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_t * Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) (alpha0 T) p‖ ^ 2 / (p : ℝ)) *
          (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) :
    (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta (alpha0 T) t ∧
        (V / 2 - (m : ℝ)) - 1 ≤ (P_1 T (alpha0 T) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
        (P_1 T (alpha0 T) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤ V / 2 - (m : ℝ) ∧
        ‖P_1 T (alpha0 T) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ≤
      (ε / (4 * (MicroWindow.SeamC.L_2 T) ^ 4)) * (alpha0 T) ^ (-(k ^ 2)) := by
  set δ : ℝ := alpha0 T
  set κ_H : ℝ := α_H / (α_H - 1)
  set K_sig : ℝ := 225 * 3000 * (8 * (κ_H + 1) + 1)
  set K_logM : ℝ := max (10 ^ 6 * κ_H * K_sig) (8 * κ_H * (C_opt_shift α_H A_H D_H + 10) + 100)
  set K_param : ℝ := α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ κ_H + 10
  have hα_pos : 0 < α_H := (by linarith only [hα1]); have hκ_ge2 : 2 ≤ κ_H := (by dsimp only [κ_H]; rw [le_div_iff₀ (by linarith only [hα1])]; linarith only [hα2])
  have hκ_pos : 0 < κ_H := (by linarith only [hκ_ge2]); have hT_pos : 0 < T := (by linarith only [hT1000])
  have hT_pi : 2 * Real.pi < T := (by linarith [Real.pi_lt_four]); have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := L_T_pos hT_pi
  have hδ_pos : 0 < δ := alpha0_pos hT_pi; have hL4_pos : 0 < MicroWindow.SeamC.L_4 T := (by linarith only [hL4_100])
  have hL3_1 : 1 ≤ MicroWindow.SeamC.L_3 T := (by have h4 : (1000 : ℝ) ≤ (MicroWindow.SeamC.L_4 T) ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL4_100 4); linarith only [hL3_ge_L4_4, h4]); have hL3_pos : 0 < MicroWindow.SeamC.L_3 T := (by linarith only [hL3_1])
  have hL2_pos : 0 < MicroWindow.SeamC.L_2 T := (by linarith only [hL2_huge]); have hL2_1 : 1 ≤ MicroWindow.SeamC.L_2 T := le_trans (by norm_num) hL2_huge
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith only [hT1000]); have hhalf_LT : Real.log T / 2 ≤ MultiscaleBulk.Bulk.L_T T := half_log_le_L_T (by linarith only [hT1000])
  have hδ_rpow_ge1 : 1 ≤ δ ^ (-(k ^ 2)) := by
    rw [Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)]
    exact Real.rpow_le_one hδ_pos.le (by linarith only [hδ_half]) (sq_nonneg k)
  have hεX_half : ε_X ≤ 1 / 4 := hεX_small.trans (by
    rw [div_le_div_iff₀ (pow_pos hL2_pos 20) (by norm_num)]
    have : (4 : ℝ) ≤ (MicroWindow.SeamC.L_2 T) ^ 20 := (le_trans (by norm_num) hL2_huge).trans (le_self_pow₀ hL2_1 (by decide))
    linarith only [this])
  have hXtilt_pos : 0 < X_tilt := by linarith only [hXtilt_gt1]
  have hlogXtilt_ge_half : (1 / 2 : ℝ) * MultiscaleBulk.Bulk.L_T T ≤ Real.log X_tilt := by nlinarith only [hlogXtilt_lo, hεX_half, hLT_pos]
  have hnn_a : 0 ≤ (α_H * A_H) ^ (-(1 / α_H)) := by positivity
  have hKp_pos : 0 < K_param := by positivity
  have hεi_pos : 0 < 1 / ε := (by positivity); have hki_pos : 0 < 1 / k := (by positivity); have hE2k_pos : 0 < Real.exp (2 * k + 2) := Real.exp_pos _
  have hκ_L3 : κ_H ≤ MicroWindow.SeamC.L_3 T := by nlinarith only [hK_L3, hκ_ge2, hnn_a, hCU_pos, hKp_pos, hCv_pos, hCM1, hCt1, hk0, hki_pos, hεi_pos, hE2k_pos]
  have hCU_L3 : 64 * (C_U + 4) ≤ MicroWindow.SeamC.L_3 T := by nlinarith only [hK_L3, hκ_ge2, hnn_a, hCU_pos, hKp_pos, hCv_pos, hCM1, hCt1, hk0, hki_pos, hεi_pos, hE2k_pos]
  have hKp_L3 : K_param ≤ MicroWindow.SeamC.L_3 T := by nlinarith only [hK_L3, hκ_ge2, hnn_a, hCU_pos, hKp_pos, hCv_pos, hCM1, hCt1, hk0, hki_pos, hεi_pos, hE2k_pos]
  have hCv_L3 : C_v ≤ MicroWindow.SeamC.L_3 T := by nlinarith only [hK_L3, hκ_ge2, hnn_a, hCU_pos, hKp_pos, hCv_pos, hCM1, hCt1, hk0, hki_pos, hεi_pos, hE2k_pos]
  have hCM_L3 : C_M ≤ MicroWindow.SeamC.L_3 T := by nlinarith only [hK_L3, hκ_ge2, hnn_a, hCU_pos, hKp_pos, hCv_pos, hCM1, hCt1, hk0, hki_pos, hεi_pos, hE2k_pos]
  have hCt_L3 : C_t ≤ MicroWindow.SeamC.L_3 T := by nlinarith only [hK_L3, hκ_ge2, hnn_a, hCU_pos, hKp_pos, hCv_pos, hCM1, hCt1, hk0, hki_pos, hεi_pos, hE2k_pos]
  have hk_L3 : 4 * k + 18 ≤ MicroWindow.SeamC.L_3 T := by nlinarith only [hK_L3, hκ_ge2, hnn_a, hCU_pos, hKp_pos, hCv_pos, hCM1, hCt1, hk0, hki_pos, hεi_pos, hE2k_pos]
  have hE2k_L3 : Real.exp (2 * k + 2) ≤ MicroWindow.SeamC.L_3 T := by nlinarith only [hK_L3, hκ_ge2, hnn_a, hCU_pos, hKp_pos, hCv_pos, hCM1, hCt1, hk0, hki_pos, hεi_pos, hE2k_pos]
  have hεi_L3 : 1 / ε ≤ MicroWindow.SeamC.L_3 T := by nlinarith only [hK_L3, hκ_ge2, hnn_a, hCU_pos, hKp_pos, hCv_pos, hCM1, hCt1, hk0, hki_pos, hεi_pos, hE2k_pos]
  have h20pi_L3 : 20 * Real.pi * (1 + (α_H * A_H) ^ (-(1 / α_H))) ≤ MicroWindow.SeamC.L_3 T := by
    have hpi : 20 * Real.pi ≤ 80 := by linarith [Real.pi_lt_four]
    nlinarith only [hpi, hK_L3, hκ_ge2, hnn_a, hCU_pos, hKp_pos, hCv_pos, hCM1, hCt1, hk0, hki_pos, hεi_pos, hE2k_pos]
  have hL3_le_L2 : MicroWindow.SeamC.L_3 T ≤ MicroWindow.SeamC.L_2 T := by nlinarith only [hL2_ge_L3_4, le_self_pow₀ hL3_1 (by decide : 4 ≠ 0), hL3_pos]
  have hV_10 : 10 ≤ V := by linarith only [hV_lo, hL2_huge]
  have hV_pos : 0 < V := by linarith only [hV_10]
  set u : ℝ := V / 2 - (m : ℝ); set W : ℝ := V / 2 + (m : ℝ)
  have hW_eq : V - u = W := by dsimp only [u, W]; ring
  have hW_lo : 30 * MicroWindow.SeamC.L_2 T ≤ W := by dsimp only [W]; linarith only [hV_lo, Nat.cast_nonneg (α := ℝ) m]
  have hW_hi : W ≤ 2 * (MicroWindow.SeamC.L_2 T) ^ 2 := by dsimp only [W]; linarith only [hm_le, hV_hi, hV_pos]
  have hW_pos : 0 < W := by linarith only [hW_lo, hL2_huge]
  set M : ℕ := ⌊Real.log W⌋₊
  have hlogW_ge : MicroWindow.SeamC.L_3 T ≤ Real.log W := by
    change Real.log (MicroWindow.SeamC.L_2 T) ≤ Real.log W; exact Real.log_le_log hL2_pos (by linarith only [hW_lo, hL2_pos])
  have hlogW_le : Real.log W ≤ 3 * MicroWindow.SeamC.L_3 T := by
    calc Real.log W ≤ Real.log (2 * (MicroWindow.SeamC.L_2 T) ^ 2) := Real.log_le_log hW_pos hW_hi
      _ = Real.log 2 + 2 * MicroWindow.SeamC.L_3 T := by rw [Real.log_mul (by norm_num) (pow_pos hL2_pos 2).ne', Real.log_pow]; norm_num; rfl
      _ ≤ 3 * MicroWindow.SeamC.L_3 T := by linarith only [Real.log_two_lt_d9, hL3_1]
  have hM_ge_expK : Real.exp K_logM ≤ (M : ℝ) := by linarith only [Nat.sub_one_lt_floor (Real.log W), hlogW_ge, hL3_expK]
  have hM_le_3L3 : (M : ℝ) ≤ 3 * MicroWindow.SeamC.L_3 T := (Nat.floor_le (by linarith only [hlogW_ge, hL3_pos])).trans hlogW_le
  have hM_ge100 : (100 : ℝ) ≤ (M : ℝ) := by
    have h1 : (100 : ℝ) ≤ K_logM := le_trans (by dsimp only [K_sig]; nlinarith only [hκ_ge2]) (le_max_left _ _)
    linarith only [Real.add_one_le_exp K_logM, hM_ge_expK, h1]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_ge100]
  have hlogM_ge_K : K_logM ≤ Real.log (M : ℝ) := by rw [← Real.log_exp K_logM]; exact Real.log_le_log (Real.exp_pos _) hM_ge_expK
  have hlogM_ge1 : 1 ≤ Real.log (M : ℝ) := le_trans (by dsimp only [K_sig]; nlinarith only [hκ_ge2]) ((le_max_left _ _).trans hlogM_ge_K)
  set W' : ℝ := κ_H * W; set x : ℝ := X_tilt ^ ((M : ℝ) / W'); set w : ℝ := W * Real.log (M : ℝ) / (16 * (M : ℝ))
  have hlogx0_eq : Real.log (x0 T) = Real.log T / (MicroWindow.SeamC.L_2 T) ^ 30 := by
    unfold x0 beta0; rw [Real.log_rpow hT_pos, show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hL2_pos.le, Real.rpow_natCast, ← div_eq_inv_mul]
  have hlogx0_5 : 1000 * (MicroWindow.SeamC.L_2 T) ^ 5 ≤ Real.log (x0 T) := by
    rw [hlogx0_eq, le_div_iff₀ (pow_pos hL2_pos 30)]
    linarith only [hLT_ge_L2_35, show 1000 * (MicroWindow.SeamC.L_2 T) ^ 5 * (MicroWindow.SeamC.L_2 T) ^ 30 = 1000 * (MicroWindow.SeamC.L_2 T) ^ 35 by ring]
  have hlogx0_ge : 1000 * MicroWindow.SeamC.L_2 T ≤ Real.log (x0 T) :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hL2_1 (by decide)) (by norm_num : (0 : ℝ) ≤ 1000)).trans hlogx0_5
  have hx0_e4 : Real.exp 4 ≤ x0 T := by
    have hx0_pos : 0 < x0 T := Real.rpow_pos_of_pos hT_pos _
    rw [← Real.exp_log hx0_pos]; exact Real.exp_le_exp.mpr (by linarith only [hlogx0_ge, hL2_huge])
  have hx0_ge2 : 2 ≤ x0 T := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (2 : ℝ) ≤ Real.exp 4).trans hx0_e4
  have hLT_ge_L2_31 : 1000 * (MicroWindow.SeamC.L_2 T) ^ 31 ≤ Real.log T :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL2_1 (by decide : 31 ≤ 35)) (by norm_num)).trans hLT_ge_L2_35
  have hw_ge_L2 : MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T ≤ w := by
    dsimp only [w]; rw [div_le_div_iff₀ hL3_pos (by positivity)]
    have h1 : 16 * (M : ℝ) ≤ 48 * MicroWindow.SeamC.L_3 T := by linarith only [hM_le_3L3]
    have hlog48 : 48 ≤ Real.log (M : ℝ) := le_trans (by dsimp only [K_sig]; nlinarith only [hκ_ge2]) ((le_max_left _ _).trans hlogM_ge_K)
    have h2 : 48 * MicroWindow.SeamC.L_2 T ≤ W * Real.log (M : ℝ) := by nlinarith only [hW_lo, hlog48, hL2_pos]
    nlinarith only [mul_le_mul h2 h1 (by positivity) (by positivity), hL2_pos, hL3_pos, hM_pos]
  have hw_ge2 : 2 ≤ w := le_trans (by
    rw [le_div_iff₀ hL3_pos]; nlinarith only [hL2_ge_L3_4, hL3_pos, one_le_pow₀ hL3_1 (n := 3),
      show (MicroWindow.SeamC.L_3 T) ^ 4 = MicroWindow.SeamC.L_3 T * (MicroWindow.SeamC.L_3 T) ^ 3 by ring]) hw_ge_L2
  -- Apply `opt_lambda_main_gap_le` at `(X_tilt, W, M)`
  have hε_M : ε_X ≤ Real.log (M : ℝ) / (32 * (M : ℝ)) := by
    refine hεX_small.trans ?_; rw [div_le_div_iff₀ (pow_pos hL2_pos 20) (by positivity)]
    have h1 : 32 * (M : ℝ) ≤ (MicroWindow.SeamC.L_2 T) ^ 20 :=
      (by linarith only [hM_le_3L3, hL2_ge_L3_4, pow_le_pow_right₀ hL3_1 (by decide : 1 ≤ 4)] : 32 * (M : ℝ) ≤ MicroWindow.SeamC.L_2 T).trans
        (le_self_pow₀ hL2_1 (by decide))
    nlinarith only [h1, hlogM_ge1, pow_pos hL2_pos 20]
  have hW_lo_CU : 64 * (C_U + 4) * (M : ℝ) ≤ W := by
    have h1 : 64 * (C_U + 4) * (M : ℝ) ≤ 3 * (MicroWindow.SeamC.L_3 T) ^ 2 := by
      nlinarith only [mul_le_mul hCU_L3 hM_le_3L3 hM_pos.le hL3_pos.le]
    nlinarith only [h1, hL2_ge_L3_4, pow_le_pow_right₀ hL3_1 (by decide : 2 ≤ 4), hW_lo]
  have hlogx_lb : 20 * Real.pi * (1 + (α_H * A_H) ^ (-(1 / α_H))) ≤ ((M : ℝ) / (κ_H * W)) * Real.log X_tilt := by
    have h1 : (MicroWindow.SeamC.L_2 T) ^ 25 ≤ ((M : ℝ) / (κ_H * W)) * Real.log X_tilt := by
      have hden : κ_H * W ≤ 2 * (MicroWindow.SeamC.L_2 T) ^ 3 := by
        have := mul_le_mul (hκ_L3.trans hL3_le_L2) hW_hi hW_pos.le hL2_pos.le
        linarith only [this, show MicroWindow.SeamC.L_2 T * (2 * (MicroWindow.SeamC.L_2 T) ^ 2) = 2 * (MicroWindow.SeamC.L_2 T) ^ 3 by ring]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hnum : (MicroWindow.SeamC.L_2 T) ^ 25 * (κ_H * W) ≤ 2 * (MicroWindow.SeamC.L_2 T) ^ 28 := by
        have := mul_le_mul_of_nonneg_left hden (pow_nonneg hL2_pos.le 25)
        linarith only [this, show (MicroWindow.SeamC.L_2 T) ^ 25 * (2 * (MicroWindow.SeamC.L_2 T) ^ 3) = 2 * (MicroWindow.SeamC.L_2 T) ^ 28 by ring]
      have h28 : 2 * (MicroWindow.SeamC.L_2 T) ^ 28 ≤ Real.log X_tilt := by
        linarith only [hlogXtilt_ge_half, hhalf_LT, hLT_ge_L2_31, pow_le_pow_right₀ hL2_1 (by decide : 28 ≤ 31), pow_nonneg hL2_pos.le 28]
      exact hnum.trans (by nlinarith only [h28, hM_ge100, pow_pos hL2_pos 28])
    exact h20pi_L3.trans ((hL3_le_L2.trans (le_self_pow₀ hL2_1 (by decide))).trans h1)
  have hlogx_ge2 : 2 ≤ ((M : ℝ) / (κ_H * W)) * Real.log X_tilt :=
    (show (2 : ℝ) ≤ 20 * Real.pi * (1 + (α_H * A_H) ^ (-(1 / α_H))) by nlinarith only [Real.pi_gt_three, hnn_a]).trans hlogx_lb
  have hβ_small : K_param * (((M : ℝ) / (κ_H * W)) * Real.log X_tilt / MultiscaleBulk.Bulk.L_T T) ≤ 1 := by
    have hlogXt_le : Real.log X_tilt ≤ 2 * MultiscaleBulk.Bulk.L_T T := by
      linarith only [Real.log_le_log hXtilt_pos hXtilt_leT, hhalf_LT]
    have hβ_ub : ((M : ℝ) / (κ_H * W)) * Real.log X_tilt / MultiscaleBulk.Bulk.L_T T ≤ 2 * (M : ℝ) / (κ_H * W) := by
      rw [div_le_iff₀ hLT_pos]
      have := mul_le_mul_of_nonneg_left hlogXt_le (show 0 ≤ (M : ℝ) / (κ_H * W) by positivity)
      linarith only [this, show (M : ℝ) / (κ_H * W) * (2 * MultiscaleBulk.Bulk.L_T T) = 2 * (M : ℝ) / (κ_H * W) * MultiscaleBulk.Bulk.L_T T by ring]
    refine (mul_le_mul_of_nonneg_left hβ_ub hKp_pos.le).trans ?_
    rw [mul_div_assoc', div_le_one (by positivity)]
    have h1 : K_param * (2 * (M : ℝ)) ≤ 6 * (MicroWindow.SeamC.L_3 T) ^ 2 := by
      nlinarith only [mul_le_mul hKp_L3 hM_le_3L3 hM_pos.le hL3_pos.le]
    nlinarith only [h1, hL2_ge_L3_4, pow_le_pow_right₀ hL3_1 (by decide : 2 ≤ 4), hW_lo, hκ_ge2]
  have hδ1_le : (1 + optBStar α_H A_H (((M : ℝ) / (κ_H * W)) * Real.log X_tilt / MultiscaleBulk.Bulk.L_T T)) * alpha0 T ≤ 3 / 2 := by
    set β' := ((M : ℝ) / (κ_H * W)) * Real.log X_tilt / MultiscaleBulk.Bulk.L_T T
    have hβ'_pos : 0 < β' := div_pos (by linarith only [hlogx_ge2]) hLT_pos
    have hβ'_le1 : β' ≤ 1 := by
      have ha : 10 ≤ K_param := by dsimp only [K_param]; have : 0 ≤ α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ κ_H := (by positivity); linarith only [this]
      nlinarith only [mul_le_mul_of_nonneg_right ha hβ'_pos.le, hβ_small]
    have hb_le : optBStar α_H A_H β' ≤ (α_H * A_H) ^ (-(1 / α_H)) * (1 / β') := by
      unfold optBStar; rw [Real.mul_rpow (by positivity) hβ'_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.rpow_neg hβ'_pos.le, one_div β']; refine inv_anti₀ hβ'_pos ?_
      calc β' = β' ^ (1 : ℝ) := (Real.rpow_one β').symm
        _ ≤ β' ^ (1 / α_H) := Real.rpow_le_rpow_of_exponent_ge hβ'_pos hβ'_le1 ((div_le_one hα_pos).mpr hα1.le)
    have hprod : (1 / β') * alpha0 T = 2 * Real.pi / (((M : ℝ) / (κ_H * W)) * Real.log X_tilt) := by
      dsimp only [β']; unfold alpha0; field_simp [hLT_pos.ne', (by linarith only [hlogx_ge2] : ((M : ℝ) / (κ_H * W)) * Real.log X_tilt ≠ 0)]
    have hba : optBStar α_H A_H β' * alpha0 T ≤ 1 / 2 := by
      calc _ ≤ ((α_H * A_H) ^ (-(1 / α_H)) * (1 / β')) * alpha0 T := mul_le_mul_of_nonneg_right hb_le hδ_pos.le
        _ = (α_H * A_H) ^ (-(1 / α_H)) * (2 * Real.pi / (((M : ℝ) / (κ_H * W)) * Real.log X_tilt)) := by rw [mul_assoc, hprod]
        _ ≤ 1 / 2 := by
            rw [mul_div_assoc', div_le_iff₀ (by linarith only [hlogx_ge2])]
            nlinarith only [hlogx_lb, hnn_a, Real.pi_pos]
    linarith only [hba, hδ_half]
  obtain ⟨hδ1_pos, _, hx2, _, hZ_2M, hgap_raw⟩ :=
    opt_lambda_main_gap_le hRH hT1000 hα1 hα2 hA hD hCU_pos hdom hXtilt_gt1 hXtilt_leT
      hεX_nn hεX_half hlogXtilt_lo hW_pos rfl
      ((Real.exp_le_exp.mpr (le_max_right _ _)).trans hM_ge_expK) hε_M hW_lo_CU hlogx_ge2 hβ_small hδ1_le hmaj
  set b_star : ℝ := optBStar α_H A_H (Real.log x / MultiscaleBulk.Bulk.L_T T)
  set δ₁ : ℝ := (1 + b_star) * δ
  have hx0_y1 : x0 T ≤ X_tilt ^ ((1 : ℝ) / W') := by
    rw [← Real.exp_log (show 0 < x0 T by linarith only [hx0_ge2]), ← Real.exp_log (Real.rpow_pos_of_pos hXtilt_pos _)]
    refine Real.exp_le_exp.mpr ?_; rw [Real.log_rpow hXtilt_pos, hlogx0_eq, one_div, ← div_eq_inv_mul]
    rw [div_le_div_iff₀ (pow_pos hL2_pos 30) (by positivity)]
    have hW'_le : W' ≤ 2 * (MicroWindow.SeamC.L_2 T) ^ 3 := by
      dsimp only [W']; have := mul_le_mul (hκ_L3.trans hL3_le_L2) hW_hi hW_pos.le hL2_pos.le
      linarith only [this, show MicroWindow.SeamC.L_2 T * (2 * (MicroWindow.SeamC.L_2 T) ^ 2) = 2 * (MicroWindow.SeamC.L_2 T) ^ 3 by ring]
    have hlogXt_ge : Real.log T / 4 ≤ Real.log X_tilt := by linarith only [hlogXtilt_ge_half, hhalf_LT]
    have h1 : Real.log T * W' ≤ 2 * Real.log T * (MicroWindow.SeamC.L_2 T) ^ 3 := by
      nlinarith only [mul_le_mul_of_nonneg_left hW'_le hlogT_pos.le]
    have h2 : 8 * (MicroWindow.SeamC.L_2 T) ^ 3 ≤ (MicroWindow.SeamC.L_2 T) ^ 30 := by
      have := mul_le_mul_of_nonneg_right ((show (8 : ℝ) ≤ MicroWindow.SeamC.L_2 T by linarith only [hL2_huge]).trans (le_self_pow₀ hL2_1 (n := 27) (by decide))) (pow_nonneg hL2_pos.le 3)
      linarith only [this, show (MicroWindow.SeamC.L_2 T) ^ 27 * (MicroWindow.SeamC.L_2 T) ^ 3 = (MicroWindow.SeamC.L_2 T) ^ 30 by ring]
    have h3 : 2 * Real.log T * (MicroWindow.SeamC.L_2 T) ^ 3 ≤ (Real.log T / 4) * (MicroWindow.SeamC.L_2 T) ^ 30 := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Real.log T / 4 by positivity)
      linarith only [this, show Real.log T / 4 * (8 * (MicroWindow.SeamC.L_2 T) ^ 3) = 2 * Real.log T * (MicroWindow.SeamC.L_2 T) ^ 3 by ring]
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right hlogXt_ge (pow_nonneg hL2_pos.le 30)))
  have hx0_le_x : x0 T ≤ x := hx0_y1.trans (Real.rpow_le_rpow_of_exponent_le hXtilt_gt1.le
    (div_le_div_of_nonneg_right (by linarith only [hM_ge100]) (by dsimp only [W']; positivity)))
  have hx0_sq : x0 T ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by linarith only [hx0_ge2]) (by linarith only [hx2]), ← Real.rpow_natCast (x0 T) 2]
    have h1 : (x0 T) ^ (2 : ℝ) ≤ (X_tilt ^ ((1 : ℝ) / W')) ^ (2 : ℝ) := Real.rpow_le_rpow (by linarith only [hx0_ge2]) hx0_y1 (by norm_num)
    rw [← Real.rpow_mul hXtilt_pos.le] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hXtilt_gt1.le (by
      rw [show (1 : ℝ) / W' * 2 = 2 / W' by ring]; exact div_le_div_of_nonneg_right (by linarith only [hM_ge100]) (by positivity)))
  have hsplit := case_b_bin_split (T := T) (X_tilt := X_tilt) (W' := W') (δ := δ) (δ₁ := δ₁) (V := V) (u := u) (w := w)
    hXtilt_gt1 (by dsimp only [W']; positivity) (by exact_mod_cast (by linarith only [hM_ge100] : (2 : ℝ) ≤ (M : ℝ))) hw_ge2 hx0_ge2 hx0_y1 hx0_sq
    (fun ρ₀ hS hlo hhi => by rw [hW_eq]; exact hgap_raw hS hlo hhi)
  -- Auxiliary length & size bounds for the 5 blocks
  have hx0_2q_len : (x0 T) ^ (2 * ⌊(2 * k + 10) * V⌋₊) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 := by
    have hT_half : T ^ (1 / 2 : ℝ) ≤ T / (Real.log T) ^ 4 := by
      rw [le_div_iff₀ (pow_pos hlogT_pos 4)]
      have h1 : (Real.log T) ^ 4 ≤ T ^ (1 / 2 : ℝ) := by
        rw [← Real.exp_log (Real.rpow_pos_of_pos hT_pos _), Real.log_rpow hT_pos]
        have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ (1 / 2 : ℝ) * Real.log T by positivity) 6
        simp [Finset.sum_range_succ, Nat.factorial] at hs
        have hlogT_big : 3840 ≤ Real.log T := le_trans (by
          have := le_self_pow₀ hL2_1 (n := 31) (by decide); linarith only [hL2_huge, this]) hLT_ge_L2_31
        have h5 : (Real.log T) ^ 4 ≤ ((1 / 2 : ℝ) * Real.log T) ^ 5 / 120 := by
          rw [show ((1 / 2 : ℝ) * Real.log T) ^ 5 / 120 = Real.log T / 3840 * (Real.log T) ^ 4 by ring]
          nlinarith only [hlogT_big, pow_nonneg hlogT_pos.le 4]
        nlinarith only [hs, h5, hlogT_pos, pow_nonneg hlogT_pos.le 2, pow_nonneg hlogT_pos.le 3, pow_nonneg hlogT_pos.le 4]
      have := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hT_pos.le (1 / 2 : ℝ))
      rwa [← Real.rpow_add hT_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at this
    have hexp : (2 * ⌊(2 * k + 10) * V⌋₊ : ℝ) * beta0 T ≤ 1 / 2 := by
      have hfl : (2 * ⌊(2 * k + 10) * V⌋₊ : ℝ) ≤ (MicroWindow.SeamC.L_2 T) ^ 3 := by
        have h1 : (⌊(2 * k + 10) * V⌋₊ : ℝ) ≤ (2 * k + 10) * V := Nat.floor_le (by positivity)
        have h2 := mul_le_mul (show 2 * (2 * k + 10) ≤ MicroWindow.SeamC.L_2 T by
          have := le_self_pow₀ hL3_1 (n := 4) (by decide); linarith only [hk_L3, hL2_ge_L3_4, this, hL3_1]) hV_hi hV_pos.le hL2_pos.le
        linarith only [h1, h2, show MicroWindow.SeamC.L_2 T * (MicroWindow.SeamC.L_2 T) ^ 2 = (MicroWindow.SeamC.L_2 T) ^ 3 by ring]
      unfold beta0; rw [show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast,
        ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hL2_pos 30) (by norm_num)]
      have := mul_le_mul_of_nonneg_right ((show (2 : ℝ) ≤ MicroWindow.SeamC.L_2 T by linarith only [hL2_huge]).trans (le_self_pow₀ hL2_1 (n := 27) (by decide))) (pow_nonneg hL2_pos.le 3)
      linarith only [hfl, this, show (MicroWindow.SeamC.L_2 T) ^ 27 * (MicroWindow.SeamC.L_2 T) ^ 3 = (MicroWindow.SeamC.L_2 T) ^ 30 by ring]
    calc (x0 T) ^ (2 * ⌊(2 * k + 10) * V⌋₊)
        = T ^ ((2 * ⌊(2 * k + 10) * V⌋₊ : ℝ) * beta0 T) := by
            unfold x0; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; push_cast; ring
      _ ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hT1000]) hexp
      _ ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 := hT_half
  have hx0_q_len : (x0 T) ^ ⌊(2 * k + 10) * V⌋₊ ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 :=
    (pow_le_pow_right₀ (by linarith only [hx0_ge2]) (by omega : ⌊(2 * k + 10) * V⌋₊ ≤ 2 * ⌊(2 * k + 10) * V⌋₊)).trans hx0_2q_len
  have he2_ge : (1 / 10 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul, show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (pow_pos (Real.exp_pos 1) 2) (by nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1])
  have hL3_big12 : (10 ^ 12 : ℝ) ≤ MicroWindow.SeamC.L_3 T := by
    have h4 := pow_le_pow_left₀ (by norm_num) hL4_big 4; norm_num at h4; linarith only [hL3_ge_L4_4, h4]
  have hL2_ge_L3_6 : 10 ^ 12 * (MicroWindow.SeamC.L_3 T) ^ 6 ≤ MicroWindow.SeamC.L_2 T := by
    have hs9 := Real.sum_le_exp_of_nonneg hL3_pos.le 9; simp [Finset.sum_range_succ, Nat.factorial] at hs9
    rw [show Real.exp (MicroWindow.SeamC.L_3 T) = MicroWindow.SeamC.L_2 T from Real.exp_log hL2_pos] at hs9
    have h8 : 10 ^ 12 * (MicroWindow.SeamC.L_3 T) ^ 6 ≤ (MicroWindow.SeamC.L_3 T) ^ 8 / 40320 := by
      have hsq' : 40320 * 10 ^ 12 ≤ (MicroWindow.SeamC.L_3 T) ^ 2 := by nlinarith only [hL3_big12]
      have := mul_le_mul_of_nonneg_right hsq' (pow_nonneg hL3_pos.le 6)
      linarith only [this, show (MicroWindow.SeamC.L_3 T) ^ 2 * (MicroWindow.SeamC.L_3 T) ^ 6 = (MicroWindow.SeamC.L_3 T) ^ 8 by ring]
    nlinarith only [hs9, h8, hL3_pos, pow_nonneg hL3_pos.le 2, pow_nonneg hL3_pos.le 3, pow_nonneg hL3_pos.le 4,
      pow_nonneg hL3_pos.le 5, pow_nonneg hL3_pos.le 6, pow_nonneg hL3_pos.le 7]
  have hw_sq_big : (2 * k + 10) * V * (100000 * (MicroWindow.SeamC.L_3 T) ^ 2) ≤ Real.exp (-2) * (w / 4) ^ 2 := by
    have hw_V : V / (96 * MicroWindow.SeamC.L_3 T) ≤ w := by
      dsimp only [w]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1' : 16 * (M : ℝ) ≤ 48 * MicroWindow.SeamC.L_3 T := by linarith only [hM_le_3L3]
      have hW_ge : V / 2 ≤ W * Real.log (M : ℝ) := (by dsimp only [W]; linarith only [Nat.cast_nonneg (α := ℝ) m] : V / 2 ≤ W).trans (le_mul_of_one_le_right hW_pos.le hlogM_ge1)
      nlinarith only [mul_le_mul_of_nonneg_left h1' hV_pos.le, hW_ge, hL3_pos]
    have hsq_w : V ^ 2 / (384 * MicroWindow.SeamC.L_3 T) ^ 2 ≤ (w / 4) ^ 2 := by
      rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) (by
        linarith only [hw_V, show V / (96 * MicroWindow.SeamC.L_3 T) / 4 = V / (384 * MicroWindow.SeamC.L_3 T) by ring]) 2
    have hL2_kill : 10 * (2 * k + 10) * (100000 * (MicroWindow.SeamC.L_3 T) ^ 2) * (384 * MicroWindow.SeamC.L_3 T) ^ 2 ≤ V := by
      have h1' : 10 * (2 * k + 10) * 100000 * 384 ^ 2 ≤ 10 ^ 12 * MicroWindow.SeamC.L_3 T := by nlinarith only [hk_L3, hk0, hL3_pos]
      have hLHS : 10 * (2 * k + 10) * (100000 * (MicroWindow.SeamC.L_3 T) ^ 2) * (384 * MicroWindow.SeamC.L_3 T) ^ 2 ≤
          10 ^ 12 * (MicroWindow.SeamC.L_3 T) ^ 6 := by
        have := mul_le_mul_of_nonneg_right h1' (pow_nonneg hL3_pos.le 4)
        have h56 : (MicroWindow.SeamC.L_3 T) ^ 5 ≤ (MicroWindow.SeamC.L_3 T) ^ 6 := pow_le_pow_right₀ hL3_1 (by decide)
        linarith only [this, h56,
          show 10 * (2 * k + 10) * 100000 * 384 ^ 2 * (MicroWindow.SeamC.L_3 T) ^ 4 =
            10 * (2 * k + 10) * (100000 * (MicroWindow.SeamC.L_3 T) ^ 2) * (384 * MicroWindow.SeamC.L_3 T) ^ 2 by ring,
          show 10 ^ 12 * MicroWindow.SeamC.L_3 T * (MicroWindow.SeamC.L_3 T) ^ 4 = 10 ^ 12 * (MicroWindow.SeamC.L_3 T) ^ 5 by ring]
      exact hLHS.trans (hL2_ge_L3_6.trans (by linarith only [hV_lo, hL2_pos]))
    have hmain_bd : (2 * k + 10) * V * (100000 * (MicroWindow.SeamC.L_3 T) ^ 2) ≤ (1 / 10 : ℝ) * (V ^ 2 / (384 * MicroWindow.SeamC.L_3 T) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hL2_kill hV_pos.le
      linarith only [this, show (2 * k + 10) * V * (100000 * (MicroWindow.SeamC.L_3 T) ^ 2) * (384 * MicroWindow.SeamC.L_3 T) ^ 2 =
        (1 / 10 : ℝ) * (10 * (2 * k + 10) * (100000 * (MicroWindow.SeamC.L_3 T) ^ 2) * (384 * MicroWindow.SeamC.L_3 T) ^ 2 * V) by ring,
        show (1 / 10 : ℝ) * (V * V) = 1 * V ^ 2 / 10 by ring]
    exact hmain_bd.trans (mul_le_mul he2_ge hsq_w (by positivity) (by positivity))
  have hZx0 : Z_lam (δ * Real.log (x0 T)) ≤ 40 * MicroWindow.SeamC.L_3 T := by
    have hlam_ge : 2 * Real.pi * beta0 T ≤ δ * Real.log (x0 T) := by
      unfold x0; rw [Real.log_rpow hT_pos]
      have h1 := mul_le_mul_of_nonneg_right hδ_lb (show 0 ≤ beta0 T * MicroWindow.SeamC.L_T T by unfold beta0 MicroWindow.SeamC.L_T; positivity)
      have h2 : 2 * Real.pi / Real.log T * (beta0 T * Real.log T) = 2 * Real.pi * beta0 T := by field_simp [hlogT_pos.ne']
      unfold MicroWindow.SeamC.L_T at h1; linarith only [h1, h2]
    have hZ := (Z_lam_anti (by unfold beta0; positivity) hlam_ge).trans (Z_lam_le_log_one_add_inv (by unfold beta0; positivity))
    have hinv : 1 + 1 / (2 * Real.pi * beta0 T) ≤ 2 * (MicroWindow.SeamC.L_2 T) ^ 30 := by
      unfold beta0; rw [show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast]
      have hrew : 1 / (2 * Real.pi * ((MicroWindow.SeamC.L_2 T) ^ 30)⁻¹) = (1 / (2 * Real.pi)) * (MicroWindow.SeamC.L_2 T) ^ 30 := by
        field_simp [(show 0 < 2 * Real.pi by positivity).ne', (pow_pos hL2_pos 30).ne']
      rw [hrew]; have hc1 : 1 / (2 * Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
      nlinarith only [hc1, one_le_pow₀ hL2_1 (n := 30)]
    calc Z_lam (δ * Real.log (x0 T)) ≤ Real.log (2 * (MicroWindow.SeamC.L_2 T) ^ 30) := hZ.trans (Real.log_le_log (by unfold beta0; positivity) hinv)
      _ = Real.log 2 + 30 * MicroWindow.SeamC.L_3 T := by rw [Real.log_mul (by norm_num) (pow_pos hL2_pos 30).ne', Real.log_pow]; norm_num; rfl
      _ ≤ 40 * MicroWindow.SeamC.L_3 T := by linarith only [Real.log_two_lt_d9, hL3_1]
  have hb_nn : 0 ≤ b_star := Real.rpow_nonneg (mul_nonneg (mul_nonneg hα_pos.le hA.le) (div_nonneg (Real.log_nonneg (by linarith only [hx2])) hLT_pos.le)) _
  have hbδ_small : b_star * δ * Real.log (x0 T) ≤ 1 := by
    have h1 : b_star * δ * Real.log x ≤ 1 := by
      have hlogx_eq : Real.log x = ((M : ℝ) / W') * Real.log X_tilt := Real.log_rpow hXtilt_pos _
      set β' : ℝ := Real.log x / MultiscaleBulk.Bulk.L_T T
      have hβ'_pos : 0 < β' := div_pos (by rw [hlogx_eq]; linarith only [hlogx_ge2]) hLT_pos
      have hprod : b_star * δ * Real.log x = 2 * Real.pi * b_star * β' := by dsimp only [δ, β']; unfold alpha0; field_simp [hLT_pos.ne']
      rw [hprod]
      have hθ_H : (α_H - 1) / α_H * κ_H = 1 := by dsimp only [κ_H]; field_simp [hα_pos.ne', (by linarith only [hα1] : α_H - 1 ≠ 0)]
      have hrew : 2 * Real.pi * b_star * β' = (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) * β' ^ ((α_H - 1) / α_H) := by
        dsimp only [b_star, optBStar]; rw [Real.mul_rpow (by positivity) hβ'_pos.le]
        have hpow : β' ^ (-(1 / α_H)) * β' = β' ^ ((α_H - 1) / α_H) := by
          rw [← Real.rpow_add_one hβ'_pos.ne']; congr 1; rw [sub_div, div_self hα_pos.ne']; ring
        calc _ = 2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H)) * (β' ^ (-(1 / α_H)) * β') := by ring
          _ = _ := by rw [hpow]
      rw [hrew]; set K' := 2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))
      have hK'β : K' ^ κ_H * β' ≤ 1 := by
        have ha : K' ^ κ_H ≤ K_param := by dsimp only [K_param, K']; have : 0 ≤ α_H * A_H + 10 := (by positivity); linarith only [this]
        rw [← hlogx_eq] at hβ_small; exact (mul_le_mul_of_nonneg_right ha hβ'_pos.le).trans hβ_small
      have hK'_nn : 0 ≤ K' := by dsimp only [K']; positivity
      have hpow := Real.rpow_le_one (mul_nonneg (Real.rpow_nonneg hK'_nn _) hβ'_pos.le) hK'β (div_nonneg (show 0 ≤ α_H - 1 by linarith only [hα1]) hα_pos.le)
      rw [Real.mul_rpow (Real.rpow_nonneg hK'_nn _) hβ'_pos.le, ← Real.rpow_mul hK'_nn,
        show κ_H * ((α_H - 1) / α_H) = 1 by rw [mul_comm]; exact hθ_H, Real.rpow_one] at hpow
      exact hpow
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [hx0_ge2]) hx0_le_x) (mul_nonneg hb_nn hδ_pos.le)).trans h1
  have hP1_bd := opt_seam_c_delta_P_shifted_prob_le hCM1 hk0 hV_10 (by linarith only [hw_ge2]) hδ_pos
    hb_nn rfl hx0_ge2 (by linarith only [hlogx0_ge, hL2_huge]) hx0_le_x
    hL3_1 (hZ_2M.trans (by linarith only [hM_le_3L3])) hZx0 hbδ_small hw_sq_big hMomP hx0_q_len
  have hP2_bd := opt_seam_c_P2_x0_prob_le hCM1 hk0 hV_10 (by linarith only [hw_ge2]) hx2 hδ1_pos hM_ge100 hZ_2M hx0_ge2 hx0_sq
    (by
      have h18 : 18 * (M : ℝ) ^ 2 ≤ 100000 * (MicroWindow.SeamC.L_3 T) ^ 2 := by
        have := pow_le_pow_left₀ hM_pos.le hM_le_3L3 2
        linarith only [this, sq_nonneg (MicroWindow.SeamC.L_3 T), show (3 * MicroWindow.SeamC.L_3 T) ^ 2 = 9 * (MicroWindow.SeamC.L_3 T) ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_left h18 (by positivity)).trans hw_sq_big) hMomSq hx0_2q_len
  have hP3_bd := opt_seam_c_Qsq_gt_x0_prob_le (V := V) (k := k) hCM1 (by linarith only [hw_ge2]) hx2 hδ1_pos hM_ge100 hZ_2M hx0_ge2
    (by
      have hexp_le1 : (M : ℝ) / W' ≤ 1 := (div_le_one (by dsimp only [W']; positivity)).mpr (by
        dsimp only [W']; nlinarith only [hM_le_3L3, hL3_le_L2, hW_lo, hκ_ge2])
      have hx0_fl1 : (1 : ℝ) ≤ (⌊x0 T⌋₊ : ℝ) ^ ⌊4 * k * V⌋₊ := one_le_pow₀ (by exact_mod_cast Nat.le_floor (by norm_num; linarith only [hx0_ge2]))
      have hXt_div : X_tilt ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 := by
        have h1 : (1 : ℝ) * X_tilt ≤ ((⌊x0 T⌋₊ ^ ⌊4 * k * V⌋₊ : ℕ) : ℝ) * X_tilt :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hx0_fl1) hXtilt_pos.le
        linarith only [h1, hXtilt_len]
      exact ((Real.rpow_le_rpow_of_exponent_le hXtilt_gt1.le hexp_le1).trans_eq (Real.rpow_one _)).trans hXt_div)
    (by
      have hx0_big : Real.log (288 * (M : ℝ) ^ 2) + (4 * k + 18) * V ≤ Real.log (x0 T) := by
        have hlogM2 : Real.log (288 * (M : ℝ) ^ 2) ≤ (MicroWindow.SeamC.L_2 T) ^ 5 := by
          have hm2 : (M : ℝ) ^ 2 ≤ 9 * (MicroWindow.SeamC.L_3 T) ^ 2 := by have := pow_le_pow_left₀ hM_pos.le hM_le_3L3 2; linarith only [this]
          have h2 : 288 * (M : ℝ) ^ 2 ≤ 3 * MicroWindow.SeamC.L_2 T := by nlinarith only [hm2, hL2_ge_L3_4, pow_le_pow_right₀ hL3_1 (by decide : 2 ≤ 4)]
          have h3 : (3 : ℝ) ≤ (MicroWindow.SeamC.L_2 T) ^ 4 := (le_trans (by norm_num) hL2_huge).trans (le_self_pow₀ hL2_1 (by decide))
          have hpow5 : (MicroWindow.SeamC.L_2 T) ^ 5 = MicroWindow.SeamC.L_2 T * (MicroWindow.SeamC.L_2 T) ^ 4 := by ring
          exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by nlinarith only [h2, h3, hL2_pos, hpow5])
        have h4kV : (4 * k + 18) * V ≤ (MicroWindow.SeamC.L_2 T) ^ 3 :=
          (mul_le_mul (hk_L3.trans hL3_le_L2) hV_hi hV_pos.le hL2_pos.le).trans_eq (by ring)
        linarith only [hlogM2, h4kV, pow_le_pow_right₀ hL2_1 (by decide : 3 ≤ 5), hlogx0_5, pow_pos hL2_pos 5]
      rw [div_le_iff₀ (by linarith only [hx0_ge2]), ← Real.exp_log (show 0 < 288 * (M : ℝ) ^ 2 by positivity),
        ← Real.exp_log (show 0 < x0 T by linarith only [hx0_ge2]), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hx0_big])) hMomSq
  have hlog_rat : Real.log (X_tilt ^ ((1 : ℝ) / W')) / Real.log (x0 T) ≤ (MicroWindow.SeamC.L_2 T) ^ 30 := by
    rw [Real.log_rpow hXtilt_pos, hlogx0_eq, div_le_iff₀ (div_pos hlogT_pos (pow_pos hL2_pos 30)),
      mul_div_cancel₀ _ (pow_pos hL2_pos 30).ne']
    have h1 : (1 : ℝ) / W' ≤ 1 := (div_le_one (by dsimp only [W']; positivity)).mpr (by dsimp only [W']; nlinarith only [hκ_ge2, hW_lo, hL2_huge])
    exact (mul_le_of_le_one_left (Real.log_nonneg hXtilt_gt1.le) h1).trans (Real.log_le_log hXtilt_pos hXtilt_leT)
  have hP4_bd := opt_seam_c_tilted_Q0_prob_le (V := V) (u := u) (W := W) (κ_H := κ_H) (X_tilt := X_tilt) (C_t := C_t) (k := k) (M := M)
    hk0 h2kV hCt1 hκ_ge2 (by linarith only [hW_lo, hL2_huge]) hδ1_pos hXtilt_gt1 hM_ge100 hlogM_ge1
    hL3_1 hx0_e4 (by linarith only [hlogx0_ge, hL2_huge]) hx0_y1 hlog_rat hZ_2M hXtilt_len
    (by
      have h1 : W ^ 2 / (192 * MicroWindow.SeamC.L_3 T) ^ 2 ≤ (w / 4) ^ 2 := by
        rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) (by
          dsimp only [w]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hm : 64 * (M : ℝ) ≤ 192 * MicroWindow.SeamC.L_3 T := by linarith only [hM_le_3L3]
          have h3 : W * (192 * MicroWindow.SeamC.L_3 T) ≤ W * Real.log (M : ℝ) * (192 * MicroWindow.SeamC.L_3 T) :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hW_pos.le hlogM_ge1) (by positivity)
          linarith only [mul_le_mul_of_nonneg_left hm hW_pos.le, h3]) 2
      have hkill : 10 * κ_H * (1300 * MicroWindow.SeamC.L_3 T) * (192 * MicroWindow.SeamC.L_3 T) ^ 2 ≤ W := by
        have hnum : 10 * κ_H * (1300 * MicroWindow.SeamC.L_3 T) * (192 * MicroWindow.SeamC.L_3 T) ^ 2 ≤ 10 ^ 12 * (MicroWindow.SeamC.L_3 T) ^ 6 := by
          have := mul_le_mul_of_nonneg_right hκ_L3 (pow_nonneg hL3_pos.le 3)
          have h46 : (MicroWindow.SeamC.L_3 T) ^ 4 ≤ (MicroWindow.SeamC.L_3 T) ^ 6 := pow_le_pow_right₀ hL3_1 (by decide)
          nlinarith only [this, h46, show MicroWindow.SeamC.L_3 T * (MicroWindow.SeamC.L_3 T) ^ 3 = (MicroWindow.SeamC.L_3 T) ^ 4 by ring,
            show 10 * κ_H * (1300 * MicroWindow.SeamC.L_3 T) * (192 * MicroWindow.SeamC.L_3 T) ^ 2 = (10 * 1300 * 192 ^ 2) * (κ_H * (MicroWindow.SeamC.L_3 T) ^ 3) by ring]
        exact hnum.trans (hL2_ge_L3_6.trans (by linarith only [hW_lo, hL2_pos]))
      have h2 : κ_H * W * (1300 * MicroWindow.SeamC.L_3 T) ≤ (1 / 10 : ℝ) * (W ^ 2 / (192 * MicroWindow.SeamC.L_3 T) ^ 2) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_right hkill hW_pos.le
        linarith only [this, show κ_H * W * (1300 * MicroWindow.SeamC.L_3 T) * (192 * MicroWindow.SeamC.L_3 T) ^ 2 =
          (1 / 10 : ℝ) * (10 * κ_H * (1300 * MicroWindow.SeamC.L_3 T) * (192 * MicroWindow.SeamC.L_3 T) ^ 2 * W) by ring,
          show (1 / 10 : ℝ) * (W * W) = 1 * W ^ 2 / 10 by ring]
      exact h2.trans (mul_le_mul he2_ge h1 (by positivity) (by positivity))) hTilt
  have hP5_bd := opt_seam_c_tilted_Qr_sum_prob_le (V := V) (u := u) (W := W) (κ_H := κ_H) (X_tilt := X_tilt) (C_t := C_t) (k := k) (M := M)
    hk0 h2kV hCt1 hκ_ge2 (by linarith only [hW_lo, hL2_huge]) hδ1_pos hXtilt_gt1 rfl
    ((Real.exp_le_exp.mpr (le_max_left _ _)).trans hM_ge_expK) hx0_y1
    (by
      rw [div_le_iff₀ (Real.log_pos hXtilt_gt1)]
      have : W ≤ Real.log X_tilt := hW_hi.trans (by
        have := mul_le_mul_of_nonneg_right ((show (8 : ℝ) ≤ MicroWindow.SeamC.L_2 T by linarith only [hL2_huge]).trans (le_self_pow₀ hL2_1 (n := 29) (by decide))) (pow_nonneg hL2_pos.le 2)
        linarith only [this, hlogXtilt_ge_half, hhalf_LT, hLT_ge_L2_31, pow_nonneg hL2_pos.le 2,
          show (MicroWindow.SeamC.L_2 T) ^ 29 * (MicroWindow.SeamC.L_2 T) ^ 2 = (MicroWindow.SeamC.L_2 T) ^ 31 by ring])
      nlinarith only [this, hκ_ge2, Real.log_pos hXtilt_gt1]) hZ_2M hXtilt_len hTilt
  -- Combine all 5 bounds and crush against `ε / (4 (L_2 T)^4)`!
  have hL2_div_L3 : 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T ≤ κ_H * W / (2 * Real.log W) := by
    rw [div_le_div_iff₀ hL3_pos (by linarith only [hlogW_ge, hL3_pos])]
    have h1 : 5 * MicroWindow.SeamC.L_2 T * (2 * Real.log W) ≤ 30 * MicroWindow.SeamC.L_2 T * MicroWindow.SeamC.L_3 T := by
      nlinarith only [hlogW_le, hL2_pos]
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hW_lo, hκ_ge2, hL2_pos]) hL3_pos.le)
  have hcrush_exp : Real.log (40 * k * (C_M + C_t * Real.exp (2 * k + 2)) * (4 * (MicroWindow.SeamC.L_2 T) ^ 4 / ε)) +
      k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2) ≤ 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T := by
    have h1 : k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2) ≤ MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T := by
      rw [le_div_iff₀ hL3_pos]
      have hk_L3' : k ≤ MicroWindow.SeamC.L_3 T := by linarith only [hk_L3, hk0]
      have hkv : k ^ 2 * C_v ≤ (MicroWindow.SeamC.L_3 T) ^ 3 :=
        (mul_le_mul (pow_le_pow_left₀ hk0.le hk_L3' 2) hCv_L3 hCv_pos.le (sq_nonneg _)).trans_eq (by ring)
      have h1L3 : 1 + (MicroWindow.SeamC.L_3 T) ^ 2 ≤ 2 * (MicroWindow.SeamC.L_3 T) ^ 2 := by nlinarith only [hL3_1]
      have hprod := mul_le_mul_of_nonneg_right (mul_le_mul hkv h1L3 (by positivity) (pow_nonneg hL3_pos.le 3)) hL3_pos.le
      exact hprod.trans (by linarith only [hL2_ge_L3_6, pow_nonneg hL3_pos.le 6,
        show (MicroWindow.SeamC.L_3 T) ^ 3 * (2 * (MicroWindow.SeamC.L_3 T) ^ 2) * MicroWindow.SeamC.L_3 T = 2 * (MicroWindow.SeamC.L_3 T) ^ 6 by ring])
    have h2 : Real.log (40 * k * (C_M + C_t * Real.exp (2 * k + 2)) * (4 * (MicroWindow.SeamC.L_2 T) ^ 4 / ε)) ≤
        4 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T := by
      have harg_le : 40 * k * (C_M + C_t * Real.exp (2 * k + 2)) * (4 * (MicroWindow.SeamC.L_2 T) ^ 4 / ε) ≤ (MicroWindow.SeamC.L_2 T) ^ 10 := by
        have hk_L3' : k ≤ MicroWindow.SeamC.L_3 T := by linarith only [hk_L3, hk0]
        have hC_sum : C_M + C_t * Real.exp (2 * k + 2) ≤ 2 * (MicroWindow.SeamC.L_3 T) ^ 2 := by
          nlinarith only [hCM_L3, mul_le_mul hCt_L3 hE2k_L3 hE2k_pos.le hL3_pos.le, hL3_1]
        have hpre : 160 * k * (C_M + C_t * Real.exp (2 * k + 2)) * (1 / ε) ≤ (MicroWindow.SeamC.L_2 T) ^ 6 := by
          have ha := mul_le_mul (mul_le_mul_of_nonneg_left hk_L3' (by norm_num : (0 : ℝ) ≤ 160)) hC_sum (by positivity) (by positivity)
          have hb := mul_le_mul ha hεi_L3 (by positivity) (by positivity)
          have h4 : 160 * k * (C_M + C_t * Real.exp (2 * k + 2)) * (1 / ε) ≤ 320 * (MicroWindow.SeamC.L_3 T) ^ 4 := by
            linarith only [hb, show 160 * MicroWindow.SeamC.L_3 T * (2 * (MicroWindow.SeamC.L_3 T) ^ 2) * MicroWindow.SeamC.L_3 T = 320 * (MicroWindow.SeamC.L_3 T) ^ 4 by ring]
          exact h4.trans ((by linarith only [hL2_ge_L3_4, pow_nonneg hL3_pos.le 4] : _ ≤ MicroWindow.SeamC.L_2 T).trans (le_self_pow₀ hL2_1 (by decide)))
        calc 40 * k * (C_M + C_t * Real.exp (2 * k + 2)) * (4 * (MicroWindow.SeamC.L_2 T) ^ 4 / ε)
            = (160 * k * (C_M + C_t * Real.exp (2 * k + 2)) * (1 / ε)) * (MicroWindow.SeamC.L_2 T) ^ 4 := by ring
          _ ≤ (MicroWindow.SeamC.L_2 T) ^ 6 * (MicroWindow.SeamC.L_2 T) ^ 4 := mul_le_mul_of_nonneg_right hpre (pow_nonneg hL2_pos.le 4)
          _ = (MicroWindow.SeamC.L_2 T) ^ 10 := by ring
      calc Real.log (40 * k * (C_M + C_t * Real.exp (2 * k + 2)) * (4 * (MicroWindow.SeamC.L_2 T) ^ 4 / ε))
          ≤ Real.log ((MicroWindow.SeamC.L_2 T) ^ 10) := Real.log_le_log (by positivity) harg_le
        _ = 10 * MicroWindow.SeamC.L_3 T := by rw [Real.log_pow]; norm_num; rfl
        _ ≤ 4 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T := by
            rw [le_div_iff₀ hL3_pos]
            nlinarith only [hL2_ge_L3_4, pow_le_pow_right₀ hL3_1 (by decide : 2 ≤ 4), sq_nonneg (MicroWindow.SeamC.L_3 T),
              show 10 * MicroWindow.SeamC.L_3 T * MicroWindow.SeamC.L_3 T = 10 * (MicroWindow.SeamC.L_3 T) ^ 2 by ring]
    linarith only [h1, h2, show MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T + 4 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T = 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T by ring]
  have hmul_tot : (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta δ t ∧
        u - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
        (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤ u ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ≤
      40 * k * (C_M + C_t * Real.exp (2 * k + 2)) * δ ^ (-(k ^ 2)) *
        Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2) - 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T) := by
    have hsum5 := hsplit.trans (add_le_add (add_le_add (add_le_add (add_le_add hP1_bd hP2_bd) hP3_bd) hP4_bd) hP5_bd)
    have hmul := mul_le_mul_of_nonneg_left hsum5 (show 0 ≤ (2 * k) * Real.exp (2 * k * V) by positivity)
    have ht123 : (2 * k) * Real.exp (2 * k * V) * (3 * C_M * Real.exp (-(4 * k + 18) * V)) ≤
        6 * k * C_M * δ ^ (-(k ^ 2)) * Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2) - 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T) := by
      have hexp_eq : Real.exp (2 * k * V) * Real.exp (-(4 * k + 18) * V) = Real.exp (-(2 * k + 18) * V) := by rw [← Real.exp_add]; congr 1; ring
      have hexp_le : Real.exp (-(2 * k + 18) * V) ≤ Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2) - 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T ≤ 5 * MicroWindow.SeamC.L_2 T := div_le_self (by positivity) hL3_1
        have h2 : 0 ≤ k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2) := by positivity
        nlinarith only [hV_lo, hk0, hV_pos, hL2_pos, h1, h2]
      calc _ = 6 * k * C_M * 1 * (Real.exp (2 * k * V) * Real.exp (-(4 * k + 18) * V)) := by ring
        _ ≤ 6 * k * C_M * δ ^ (-(k ^ 2)) * Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2) - 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T) := by
            rw [hexp_eq]; exact mul_le_mul (mul_le_mul_of_nonneg_left hδ_rpow_ge1 (by positivity)) hexp_le (Real.exp_pos _).le (by positivity)
    have hadd_ex : Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2)) *
        Real.exp (-(5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T)) =
        Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2) - 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    have h2kW : 2 * k * W ≤ κ_H * W := mul_le_mul_of_nonneg_right (by linarith only [hk_le]) hW_pos.le
    have hVu : 2 * k * V + 2 * k * (1 - u) = 2 * k * W + 2 * k := by dsimp only [u, W]; ring
    have ht4 : (2 * k) * Real.exp (2 * k * V) * (4 * C_t * Real.exp (2 * k * (1 - u)) *
          Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) * Real.exp 2 * Real.exp (-2 * κ_H * W)) ≤
        8 * k * C_t * Real.exp (2 * k + 2) * δ ^ (-(k ^ 2)) *
          Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2) - 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T) := by
      have hexp_W : Real.exp (2 * k * V) * Real.exp (2 * k * (1 - u)) * Real.exp 2 * Real.exp (-2 * κ_H * W) ≤
          Real.exp (2 * k + 2) * Real.exp (-(5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T ≤ κ_H * W :=
          (div_le_self (by positivity) hL3_1).trans (by nlinarith only [hW_lo, hκ_ge2, hL2_pos])
        linarith only [hVu, h2kW, h1]
      calc _ = 8 * k * C_t * Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
            (Real.exp (2 * k * V) * Real.exp (2 * k * (1 - u)) * Real.exp 2 * Real.exp (-2 * κ_H * W)) := by ring
        _ ≤ 8 * k * C_t * (δ ^ (-(k ^ 2)) * Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2))) *
            (Real.exp (2 * k + 2) * Real.exp (-(5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_sigP1 (by positivity)) hexp_W (by positivity) (by positivity)
        _ = 8 * k * C_t * Real.exp (2 * k + 2) * δ ^ (-(k ^ 2)) *
            (Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2)) * Real.exp (-(5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T))) := by ring
        _ = _ := by rw [hadd_ex]
    have ht5 : (2 * k) * Real.exp (2 * k * V) * (4 * C_t * Real.exp (2 * k * (1 - u)) *
          Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
          Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W))) ≤
        8 * k * C_t * Real.exp (2 * k + 2) * δ ^ (-(k ^ 2)) *
          Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2) - 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T) := by
      have hexp_W : Real.exp (2 * k * V) * Real.exp (2 * k * (1 - u)) * Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W)) ≤
          Real.exp (2 * k + 2) * Real.exp (-(5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hVu, h2kW, hL2_div_L3])
      calc _ = 8 * k * C_t * Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
            (Real.exp (2 * k * V) * Real.exp (2 * k * (1 - u)) * Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W))) := by ring
        _ ≤ 8 * k * C_t * (δ ^ (-(k ^ 2)) * Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2))) *
            (Real.exp (2 * k + 2) * Real.exp (-(5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_sigP1 (by positivity)) hexp_W (by positivity) (by positivity)
        _ = 8 * k * C_t * Real.exp (2 * k + 2) * δ ^ (-(k ^ 2)) *
            (Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2)) * Real.exp (-(5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T))) := by ring
        _ = _ := by rw [hadd_ex]
    set tailF : ℝ := δ ^ (-(k ^ 2)) * Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2) - 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T)
    have hcoef : 6 * k * C_M + 8 * k * C_t * Real.exp (2 * k + 2) + 8 * k * C_t * Real.exp (2 * k + 2) ≤
        40 * k * (C_M + C_t * Real.exp (2 * k + 2)) := by
      have hc : 6 * C_M + 16 * C_t * Real.exp (2 * k + 2) ≤ 40 * (C_M + C_t * Real.exp (2 * k + 2)) := by nlinarith only [hCM1, hCt1, hE2k_pos]
      nlinarith only [mul_le_mul_of_nonneg_left hc hk0.le]
    have hcomb : (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta δ t ∧
        u - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
        (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤ u ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ≤
        (6 * k * C_M + 8 * k * C_t * Real.exp (2 * k + 2) + 8 * k * C_t * Real.exp (2 * k + 2)) * tailF := by
      refine hmul.trans ?_
      rw [mul_add, mul_add, show (2 * k) * Real.exp (2 * k * V) * (C_M * Real.exp (-(4 * k + 18) * V) + C_M * Real.exp (-(4 * k + 18) * V) + C_M * Real.exp (-(4 * k + 18) * V)) =
        (2 * k) * Real.exp (2 * k * V) * (3 * C_M * Real.exp (-(4 * k + 18) * V)) by ring]
      exact (add_le_add (add_le_add ht123 ht4) ht5).trans_eq (by dsimp only [tailF]; ring)
    exact hcomb.trans ((mul_le_mul_of_nonneg_right hcoef (by dsimp only [tailF]; positivity)).trans_eq (by dsimp only [tailF]; ring))
  refine hmul_tot.trans ?_
  have hexp_kill : 40 * k * (C_M + C_t * Real.exp (2 * k + 2)) *
      Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2) - 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T) ≤
      ε / (4 * (MicroWindow.SeamC.L_2 T) ^ 4) := by
    have h1 := Real.exp_le_exp.mpr hcrush_exp
    rw [Real.exp_add, Real.exp_log (by positivity)] at h1
    rw [le_div_iff₀ (by positivity)]
    have hrew : 40 * k * (C_M + C_t * Real.exp (2 * k + 2)) *
        Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2) - 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T) *
        (4 * (MicroWindow.SeamC.L_2 T) ^ 4) =
        ε * ((40 * k * (C_M + C_t * Real.exp (2 * k + 2)) * (4 * (MicroWindow.SeamC.L_2 T) ^ 4 / ε) *
          Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2))) *
          Real.exp (-(5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T))) := by
      have heq : Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2) - 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T) =
          Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2)) * Real.exp (-(5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T)) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      rw [heq]; field_simp [hε.ne']
    rw [hrew]
    have hle1 : (40 * k * (C_M + C_t * Real.exp (2 * k + 2)) * (4 * (MicroWindow.SeamC.L_2 T) ^ 4 / ε) *
        Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2))) *
        Real.exp (-(5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_3 T))).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    exact mul_le_of_le_one_right hε.le hle1
  have := mul_le_mul_of_nonneg_right hexp_kill (Real.rpow_nonneg hδ_pos.le (-(k ^ 2)))
  linarith only [this]

/-- Concrete non-vacuity witness for `OptLambdaSeamCCaseB`: `alpha0_micro_window_bounds` at `T = exp (exp 101)`. -/
example : (2 * Real.pi) / MicroWindow.SeamC.L_T (Real.exp (Real.exp 101)) ≤ alpha0 (Real.exp (Real.exp 101)) := by
  have hT1000 : 1000 ≤ Real.exp (Real.exp 101) := by
    have hs := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ Real.exp 101) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hs; nlinarith only [hs, Real.add_one_le_exp (101 : ℝ)]
  exact (alpha0_micro_window_bounds hT1000 (by unfold L_2; rw [Real.log_exp, Real.log_exp]; norm_num)).1

end
end MultiscaleBulk.OptB2Closure
