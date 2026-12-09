/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.B2Collapse.GeneralKHoloTiltLocal
import MicroWindow.LargeLambda.HolomorphicProdTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-5 `B25B2Collapse` — General-`k` Holomorphic Product Tilt (`GeneralKHoloTilt`)

Generalizes `F141LargeLambda.HolomorphicProd{Diag,Shift,Tilt}` from `k = 1/2` to arbitrary
`k > 0` (100% pure Mathlib, `Bucket B = 0`, zero `sorry`, standard axioms; building on the
local prime majorants in `GeneralKHoloTiltLocal`):
1. `dirichletPolyDiag_and_shift_prod_tilt_k_le`: global diagonal & prime-shift bounds for
   `E_N(k P₁) · E_N(k Q_{sq, P₂})` reusing `F141LargeLambda.norm_dirichletConv_prod_tilt_le`
   via coefficient scaling `c ↦ (2k) c`.
2. `general_k_hol_tilt_disc`: discrete RH BFM bound
   `E_disc T [‖E_N(k P_{x_big}) · E_N(k Q_{> M₀(k)})‖²] ≤ C_hd(k) * δ ^ (-k²)` for all `k > 0`,
   `N = ⌊C_N L_2 T⌋₊`, `T ≥ T_hd(k, C_N)`, and `(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC
open MicroWindow.LargeLambda
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb

namespace MultiscaleBulk.B2Collapse

noncomputable section


/-! ## 2. Global Diagonal & Prime-Shift Bounds for General `k > 0` -/

/-- Master diagonal + prime-shift bound for `E_N(k P₁) · E_N(k Q_{sq, P₂})` (`k > 0`):
scaling `c₁ ↦ (2k) c₁, c₂ ↦ (2k) c₂` reuses `norm_dirichletConv_prod_tilt_le` directly. -/
theorem dirichletPolyDiag_and_shift_prod_tilt_k_le {k : ℝ} (hk : 0 < k)
    {P₁ P₂ : Finset ℕ} (hP₁ : ∀ p ∈ P₁, Nat.Prime p) (hP₂_sub : P₂ ⊆ P₁)
    {B₁ : ℝ} (hB₁ : 2 ≤ B₁) (hP₁_le : ∀ p ∈ P₁, (p : ℝ) ≤ B₁)
    (N X : ℕ) (c₁ c₂ : ℕ → ℂ)
    (hc₁ : ∀ p ∈ P₁, ‖c₁ p‖ ≤ 12) (hc₂ : ∀ p ∈ P₂, holTiltCutoff k < p ∧ ‖c₂ p‖ ≤ 6) :
    let c₁' : ℕ → ℂ := fun p => ((2 * k : ℝ) : ℂ) * c₁ p
    let c₂' : ℕ → ℂ := fun p => ((2 * k : ℝ) : ℂ) * c₂ p
    let a := dirichletConv (blockExpCoeff P₁ (1 / 2) N c₁') (sqBlockExpCoeff P₂ (1 / 2) N c₂')
    let C_diag : ℝ := 4 * (12 * k + 1) ^ 4
    let C_sh : ℝ := 12 * k * Real.log B₁ + 72 * k + 600 * (12 * k + 1) ^ 2 +
      (holTiltCutoff k : ℝ) * Real.log (holTiltCutoff k : ℝ) * Real.exp (24 * k)
    dirichletPolyDiag X a ≤ Real.exp (k ^ 2 * (∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + C_diag) ∧
    |dirichletPolyShift X a| ≤ C_sh * Real.exp (k ^ 2 * (∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + C_diag) := by
  intro c₁' c₂' a C_diag C_sh
  let u : ℕ → ℝ := fun p => ‖c₁' p‖ / 2
  let v : ℕ → ℝ := fun p => if p ∈ P₂ then ‖c₂' p‖ / 2 else 0
  have hu_eq : ∀ p, u p = k * ‖c₁ p‖ := fun p => by
    dsimp only [u, c₁']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * k)]; ring
  have hv_eq : ∀ p, v p = if p ∈ P₂ then k * ‖c₂ p‖ else 0 := fun p => by
    dsimp only [v, c₂']; split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * k)]; ring
    · rfl
  have hu : ∀ p, 0 ≤ u p := fun p => by rw [hu_eq]; positivity
  have hv : ∀ p, 0 ≤ v p := fun p => by rw [hv_eq]; split_ifs <;> positivity
  set E := 3 * N
  have ha_supp : ∀ m : ℕ, a m ≠ 0 → isSmoothOn P₁ m ∧ ∀ p ∈ P₁, m.factorization p ≤ E := by
    intro m hne
    have hmaj_ne : majA u v P₁ m ≠ 0 := by
      intro h0
      have hle := norm_dirichletConv_prod_tilt_le hP₁ hP₂_sub N c₁' c₂' m
      change ‖a m‖ ≤ majA u v P₁ m at hle
      rw [h0] at hle; exact hne (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    have hsm : isSmoothOn P₁ m := by unfold majA at hmaj_ne; by_contra h; simp [h] at hmaj_ne
    refine ⟨hsm, fun p _ => ?_⟩
    unfold a dirichletConv at hne
    obtain ⟨d, hd, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : d.primeFactorsList.length ≤ N := by
      unfold blockExpCoeff at hterm_ne; split_ifs at hterm_ne with hc
      · exact hc.2
      · simp at hterm_ne
    have h2 : ∃ q : ℕ, m / d = q ^ 2 ∧ q.primeFactorsList.length ≤ N ∧ 0 < q := by
      unfold sqBlockExpCoeff at hterm_ne; split_ifs at hterm_ne with hc
      · obtain ⟨q, hq1, hq2, hq3⟩ := hc; exact ⟨q, hq1, hq3, hq2.1⟩
      · simp at hterm_ne
    obtain ⟨q, hmd, hqlen, hqpos⟩ := h2
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hsm.1
    have hmul : m = d * q ^ 2 := by rw [← hmd]; exact (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm
    have hfac : m.factorization p = d.factorization p + 2 * q.factorization p := by
      conv_lhs => rw [hmul]
      rw [Nat.factorization_mul hd_pos.ne' (pow_ne_zero 2 hqpos.ne'), Nat.factorization_pow]; simp
    have hle_len : ∀ n : ℕ, 0 < n → n.factorization p ≤ n.primeFactorsList.length := fun n hn => by
      rw [primeFactorsList_length_eq_sum_factorization]
      by_cases hpn : p ∈ n.primeFactors
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hpn
      · have : n.factorization p = 0 := by
          by_cases hpr : Nat.Prime p
          · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd => hpn (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hn.ne'⟩)
          · exact Nat.factorization_eq_zero_of_not_prime n hpr
        omega
    have := hle_len d hd_pos; have := hle_len q hqpos; omega
  have hcase : ∀ p ∈ P₁, u p ≤ 12 * k ∧ ((p ≤ holTiltCutoff k ∧ v p = 0) ∨ (holTiltCutoff k < p ∧ v p ≤ 6 * k)) := fun p hp => by
    refine ⟨by rw [hu_eq]; nlinarith [hc₁ p hp], ?_⟩
    by_cases hM : p ≤ holTiltCutoff k
    · left; refine ⟨hM, ?_⟩; rw [hv_eq]; split_ifs with h2
      · exfalso; have := (hc₂ p h2).1; omega
      · rfl
    · right; refine ⟨by omega, ?_⟩; rw [hv_eq]; split_ifs with h2
      · nlinarith [(hc₂ p h2).2]
      · positivity
  set D_prod : ℝ := ∏ p ∈ P₁, ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e
  have hD_nn : 0 ≤ D_prod := Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hD_le : D_prod ≤ Real.exp (k ^ 2 * (∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + C_diag) := by
    have hprod_le : D_prod ≤ ∏ p ∈ P₁,
        Real.exp ((u p) ^ 2 / (p : ℝ) +
          if holTiltCutoff k < p then 4 * (12 * k + 1) ^ 4 / ((p : ℝ) ^ 2) else 0) :=
      Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg p) e))
        fun p hp => local_diag_factor_k_le hk hu hv (hP₁ p hp) E (hcase p hp).1 (hcase p hp).2
    rw [← Real.exp_sum, Finset.sum_add_distrib] at hprod_le
    refine hprod_le.trans (Real.exp_le_exp.mpr (add_le_add ?_ ?_))
    · have heq : ∑ p ∈ P₁, (u p) ^ 2 / (p : ℝ) = k ^ 2 * ∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [hu_eq, mul_pow]; ring
      linarith
    · set M_max := P₁.sup id
      have hsub : P₁.filter (fun p => holTiltCutoff k < p) ⊆ Finset.Ioc 1 M_max := fun p hp => by
        obtain ⟨hp1, hgt⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Ioc.mpr ⟨(hP₁ p hp1).one_lt, Finset.le_sup (f := id) hp1⟩
      have hsum_inv2 : ∑ p ∈ P₁.filter (fun p => holTiltCutoff k < p), (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
        calc _ ≤ ∑ n ∈ Finset.Ioc 1 M_max, (1 : ℝ) / ((n : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ 1 / (1 : ℝ) := sum_inv_sq_Ioc_le 1 M_max le_rfl
          _ = 1 := by norm_num
      have hrew : ∑ p ∈ P₁, (if holTiltCutoff k < p then 4 * (12 * k + 1) ^ 4 / ((p : ℝ) ^ 2) else 0) =
          C_diag * ∑ p ∈ P₁.filter (fun p => holTiltCutoff k < p), (1 : ℝ) / ((p : ℝ) ^ 2) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> [ring; ring]
      rw [hrew]; nlinarith [show (0 : ℝ) ≤ C_diag by positivity]
  set S_n := (Finset.Icc 1 X).filter (fun n => isSmoothOn P₁ n ∧ ∀ p ∈ P₁, n.factorization p ≤ E)
  -- Part 1: Diagonal bound
  have hdiag_bd : dirichletPolyDiag X a ≤ Real.exp (k ^ 2 * (∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + C_diag) := by
    unfold dirichletPolyDiag
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
      (fun n => isSmoothOn P₁ n ∧ ∀ p ∈ P₁, n.factorization p ≤ E)]
    have h0 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬(isSmoothOn P₁ n ∧ ∀ p ∈ P₁, n.factorization p ≤ E)),
        ‖a n‖ ^ 2 / (n : ℝ) = 0 := Finset.sum_eq_zero fun n hn => by
      have han : a n = 0 := by by_contra hne; exact (Finset.mem_filter.mp hn).2 (ha_supp n hne)
      simp [han]
    rw [h0, add_zero]
    have hterm : ∀ n ∈ S_n, ‖a n‖ ^ 2 / (n : ℝ) ≤
        ∏ p ∈ P₁, (alphaCoeff u v p (n.factorization p)) ^ 2 / (p : ℝ) ^ (n.factorization p) := fun n hn => by
      have hsm := (Finset.mem_filter.mp hn).2.1
      have hsq : ‖a n‖ ^ 2 ≤ (majA u v P₁ n) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_dirichletConv_prod_tilt_le hP₁ hP₂_sub N c₁' c₂' n) 2
      calc ‖a n‖ ^ 2 / (n : ℝ) ≤ (majA u v P₁ n) ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right hsq (Nat.cast_nonneg _)
        _ = (∏ p ∈ P₁, (alphaCoeff u v p (n.factorization p)) ^ 2) / (∏ p ∈ P₁, (p : ℝ) ^ (n.factorization p)) := by
            unfold majA; simp only [hsm, ↓reduceIte, Finset.prod_pow]; rw [cast_eq_prod_prime_pow_of_smooth hP₁ hsm]
        _ = ∏ p ∈ P₁, (alphaCoeff u v p (n.factorization p)) ^ 2 / (p : ℝ) ^ (n.factorization p) := (Finset.prod_div_distrib _ _).symm
    exact ((Finset.sum_le_sum hterm).trans
      (sum_smooth_prod_le_prod_sum hP₁ X E (fun p e => (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e) fun _ _ _ => by positivity)).trans hD_le
  -- Part 2: Prime-shift bound
  have hshift_bd : |dirichletPolyShift X a| ≤ C_sh * Real.exp (k ^ 2 * (∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + C_diag) := by
    have habs_le : |dirichletPolyShift X a| ≤
        ∑ p ∈ P₁, Real.log (p : ℝ) * ∑ r ∈ Finset.Icc 1 E,
          ∑ n ∈ S_n, majA u v P₁ (p ^ r * n) * majA u v P₁ n / ((p ^ r * n : ℕ) : ℝ) := by
      unfold dirichletPolyShift
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ n ∈ Finset.Icc 1 X, |∑ q ∈ Finset.Icc 2 (X / n), (a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)|
          ≤ ∑ n ∈ Finset.Icc 1 X, ∑ q ∈ Finset.Icc 2 (X / n),
              |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ S_n, ∑ p ∈ P₁, ∑ r ∈ Finset.Icc 1 E,
              Real.log (p : ℝ) * (majA u v P₁ (p ^ r * n) * majA u v P₁ n / ((p ^ r * n : ℕ) : ℝ)) := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
              (fun n => isSmoothOn P₁ n ∧ ∀ p ∈ P₁, n.factorization p ≤ E)]
            have h0 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬(isSmoothOn P₁ n ∧ ∀ p ∈ P₁, n.factorization p ≤ E)),
                ∑ q ∈ Finset.Icc 2 (X / n), |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| = 0 :=
              Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun q _ => by
                have han : a n = 0 := by by_contra hne; exact (Finset.mem_filter.mp hn).2 (ha_supp n hne)
                simp [han]
            rw [h0, add_zero]
            refine Finset.sum_le_sum fun n hn => ?_
            set Q_act := (Finset.Icc 2 (X / n)).filter (fun q => IsPrimePow q ∧ a (q * n) ≠ 0)
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 (X / n)) (fun q => IsPrimePow q ∧ a (q * n) ≠ 0)]
            have hq0 : ∑ q ∈ (Finset.Icc 2 (X / n)).filter (fun q => ¬(IsPrimePow q ∧ a (q * n) ≠ 0)),
                |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| = 0 :=
              Finset.sum_eq_zero fun q hq => by
                by_cases hpp : IsPrimePow q
                · have ha0 : a (q * n) = 0 := by by_contra hne; exact (Finset.mem_filter.mp hq).2 ⟨hpp, hne⟩
                  simp [ha0]
                · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]; simp
            rw [hq0, add_zero]
            let ψ : ℕ → ℕ × ℕ := fun q => (q.minFac, q.factorization q.minFac)
            have hmaps : ∀ q ∈ Q_act, ψ q ∈ P₁ ×ˢ Finset.Icc 1 E := fun q hq => by
              obtain ⟨_, hpp, hne⟩ := Finset.mem_filter.mp hq
              obtain ⟨p, r, hp_pr, hr0, hpr⟩ := (isPrimePow_nat_iff q).mp hpp
              have hmf : q.minFac = p := by rw [← hpr, minFac_prime_pow hp_pr (by omega)]
              have hfac : q.factorization p = r := by rw [← hpr, hp_pr.factorization_pow]; simp
              obtain ⟨hsm_qn, hle_qn⟩ := ha_supp (q * n) hne
              have hqn_ne : q * n ≠ 0 := by have := hsm_qn.1; omega
              have hn_ne : n ≠ 0 := by have := (Finset.mem_filter.mp hn).2.1.1; omega
              have hp_in : p ∈ P₁ := hsm_qn.2 p (Nat.mem_primeFactors.mpr
                ⟨hp_pr, dvd_mul_of_dvd_left (hpr ▸ dvd_pow_self p (by omega)) n, hqn_ne⟩)
              have hr_le : r ≤ E := by
                have hle := hle_qn p hp_in
                have hmul_fac : (q * n).factorization p = r + n.factorization p := by
                  rw [Nat.factorization_mul (by rw [← hpr]; exact pow_ne_zero r hp_pr.ne_zero) hn_ne]
                  simp [Finsupp.coe_add, hfac]
                omega
              dsimp only [ψ]; rw [hmf, hfac]
              exact Finset.mem_product.mpr ⟨hp_in, Finset.mem_Icc.mpr ⟨by omega, hr_le⟩⟩
            have hinj : Set.InjOn ψ (Q_act : Set ℕ) := fun q₁ hq₁ q₂ hq₂ heq => by
              obtain ⟨p₁, r₁, hp₁, hr₁, hpr₁⟩ := (isPrimePow_nat_iff q₁).mp (Finset.mem_filter.mp hq₁).2.1
              obtain ⟨p₂, r₂, hp₂, hr₂, hpr₂⟩ := (isPrimePow_nat_iff q₂).mp (Finset.mem_filter.mp hq₂).2.1
              have hmf₁ : q₁.minFac = p₁ := by rw [← hpr₁, minFac_prime_pow hp₁ (by omega)]
              have hmf₂ : q₂.minFac = p₂ := by rw [← hpr₂, minFac_prime_pow hp₂ (by omega)]
              have hfac₁ : q₁.factorization p₁ = r₁ := by rw [← hpr₁, hp₁.factorization_pow]; simp
              have hfac₂ : q₂.factorization p₂ = r₂ := by rw [← hpr₂, hp₂.factorization_pow]; simp
              simp only [ψ, hmf₁, hmf₂, hfac₁, hfac₂, Prod.mk.injEq] at heq
              rw [← hpr₁, ← hpr₂, heq.1, heq.2]
            have hpt : ∀ q ∈ Q_act, |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| ≤
                Real.log ((ψ q).1 : ℝ) * (majA u v P₁ ((ψ q).1 ^ (ψ q).2 * n) * majA u v P₁ n / (((ψ q).1 ^ (ψ q).2 * n : ℕ) : ℝ)) := fun q hq => by
              obtain ⟨p, r, hp_pr, hr0, hpr⟩ := (isPrimePow_nat_iff q).mp (Finset.mem_filter.mp hq).2.1
              have hmf : q.minFac = p := by rw [← hpr, minFac_prime_pow hp_pr (by omega)]
              have hfac : q.factorization p = r := by rw [← hpr, hp_pr.factorization_pow]; simp
              simp only [ψ, hmf, hfac, hpr]
              rw [abs_div, abs_mul, abs_of_nonneg (a := Λ q) ArithmeticFunction.vonMangoldt_nonneg,
                abs_of_nonneg (a := ((q * n : ℕ) : ℝ)) (Nat.cast_nonneg _),
                show Λ q = Real.log (p : ℝ) by rw [← hpr, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
                  ArithmeticFunction.vonMangoldt_apply_prime hp_pr]]
              have hre : |(a (q * n) * starRingEnd ℂ (a n)).re| ≤ majA u v P₁ (q * n) * majA u v P₁ n :=
                ((Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])).trans
                  (mul_le_mul (norm_dirichletConv_prod_tilt_le hP₁ hP₂_sub N c₁' c₂' (q * n))
                    (norm_dirichletConv_prod_tilt_le hP₁ hP₂_sub N c₁' c₂' n) (norm_nonneg _) (majA_nonneg hu hv P₁ _))
              rw [mul_div_assoc', mul_comm (Real.log (p : ℝ))]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hre (Real.log_nonneg (by exact_mod_cast hp_pr.one_le))) (Nat.cast_nonneg _)
            calc ∑ q ∈ Q_act, |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)|
                ≤ ∑ t ∈ Q_act.image ψ, Real.log (t.1 : ℝ) *
                    (majA u v P₁ (t.1 ^ t.2 * n) * majA u v P₁ n / ((t.1 ^ t.2 * n : ℕ) : ℝ)) := by
                  rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]; exact Finset.sum_le_sum hpt
              _ ≤ ∑ t ∈ P₁ ×ˢ Finset.Icc 1 E, Real.log (t.1 : ℝ) *
                    (majA u v P₁ (t.1 ^ t.2 * n) * majA u v P₁ n / ((t.1 ^ t.2 * n : ℕ) : ℝ)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun t ht _ =>
                    mul_nonneg (Real.log_nonneg (by exact_mod_cast (hP₁ t.1 (Finset.mem_product.mp ht).1).one_le))
                      (div_nonneg (mul_nonneg (majA_nonneg hu hv P₁ _) (majA_nonneg hu hv P₁ _)) (Nat.cast_nonneg _))
              _ = ∑ p ∈ P₁, ∑ r ∈ Finset.Icc 1 E, Real.log (p : ℝ) *
                    (majA u v P₁ (p ^ r * n) * majA u v P₁ n / ((p ^ r * n : ℕ) : ℝ)) := Finset.sum_product _ _ _
        _ = ∑ p ∈ P₁, Real.log (p : ℝ) * ∑ r ∈ Finset.Icc 1 E,
              ∑ n ∈ S_n, majA u v P₁ (p ^ r * n) * majA u v P₁ n / ((p ^ r * n : ℕ) : ℝ) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hfac_ge1 : ∀ p' ∈ P₁, (1 : ℝ) ≤ ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p' e) ^ 2 / (p' : ℝ) ^ e := fun p' _ => by
      have h0 := Finset.single_le_sum (f := fun e => (alphaCoeff u v p' e) ^ 2 / (p' : ℝ) ^ e)
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos E))
      simp only [alphaCoeff_zero, pow_zero, one_pow, div_one] at h0
      exact h0
    have hinner_p : ∀ p ∈ P₁,
        ∑ r ∈ Finset.Icc 1 E, ∑ n ∈ S_n, majA u v P₁ (p ^ r * n) * majA u v P₁ n / ((p ^ r * n : ℕ) : ℝ) ≤
          D_prod * ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
            alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) := fun p hp => by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
      have hpr_p := hP₁ p hp
      let g : ℕ → ℕ → ℝ := fun q e =>
        if q = p then alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r)
        else (alphaCoeff u v q e) ^ 2 / (q : ℝ) ^ e
      have hrew : ∀ n ∈ S_n, majA u v P₁ (p ^ r * n) * majA u v P₁ n / ((p ^ r * n : ℕ) : ℝ) =
          ∏ q ∈ P₁, g q (n.factorization q) := fun n hn => by
        have hsm_n := (Finset.mem_filter.mp hn).2.1
        have hn_ne : n ≠ 0 := by have := hsm_n.1; omega
        have hsm_prn : isSmoothOn P₁ (p ^ r * n) := by
          refine ⟨Nat.mul_pos (pow_pos hpr_p.pos r) hsm_n.1, fun q hq => ?_⟩
          obtain ⟨hqr, hdvd, _⟩ := Nat.mem_primeFactors.mp hq
          rcases hqr.dvd_mul.mp hdvd with h1 | h2
          · rwa [(Nat.prime_dvd_prime_iff_eq hqr hpr_p).mp (hqr.dvd_of_dvd_pow h1)]
          · exact hsm_n.2 q (Nat.mem_primeFactors.mpr ⟨hqr, h2, hn_ne⟩)
        have hfac_prn : ∀ q : ℕ, (p ^ r * n).factorization q = (if q = p then r else 0) + n.factorization q := fun q => by
          rw [Nat.factorization_mul (pow_ne_zero r hpr_p.ne_zero) hn_ne, hpr_p.factorization_pow]
          simp [Finsupp.single_apply, eq_comm]
        unfold majA; simp only [hsm_n, hsm_prn, ↓reduceIte]
        rw [← Finset.prod_mul_distrib, cast_eq_prod_prime_pow_of_smooth hP₁ hsm_prn, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun q _ => ?_
        dsimp only [g]; rw [hfac_prn q]; by_cases hqp : q = p
        · subst hqp; simp [add_comm]
        · simp [hqp, sq]
      rw [Finset.sum_congr rfl hrew]
      refine (sum_smooth_prod_le_prod_sum hP₁ X E g fun q _ e => by
        dsimp only [g]; split_ifs
        · exact div_nonneg (mul_nonneg (alphaCoeff_nonneg hu hv p _) (alphaCoeff_nonneg hu hv p _)) (by positivity)
        · exact div_nonneg (sq_nonneg _) (by positivity)).trans ?_
      rw [← Finset.mul_prod_erase P₁ _ hp]
      have herase : ∏ q ∈ P₁.erase p, ∑ e ∈ Finset.range (E + 1), g q e =
          ∏ q ∈ P₁.erase p, ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v q e) ^ 2 / (q : ℝ) ^ e :=
        Finset.prod_congr rfl fun q hq => Finset.sum_congr rfl fun e _ => by dsimp only [g]; simp [(Finset.mem_erase.mp hq).1]
      have hp_term : ∑ e ∈ Finset.range (E + 1), g p e =
          ∑ e ∈ Finset.range (E + 1), alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) :=
        Finset.sum_congr rfl fun e _ => by dsimp only [g]; simp
      rw [herase, hp_term, mul_comm]
      have herase_le : ∏ q ∈ P₁.erase p, ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v q e) ^ 2 / (q : ℝ) ^ e ≤ D_prod := by
        dsimp only [D_prod]; rw [← Finset.mul_prod_erase P₁ _ hp]
        have hnn : 0 ≤ ∏ q ∈ P₁.erase p, ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v q e) ^ 2 / (q : ℝ) ^ e :=
          Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
        nlinarith [hfac_ge1 p hp]
      exact mul_le_mul_of_nonneg_right herase_le
        (Finset.sum_nonneg fun _ _ => div_nonneg (mul_nonneg (alphaCoeff_nonneg hu hv p _) (alphaCoeff_nonneg hu hv p _)) (by positivity))
    have hsum_log : ∑ p ∈ P₁, Real.log (p : ℝ) * ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
        alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤ C_sh := by
      have hpt := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
        (local_shift_factor_k_le hk hu hv (hP₁ p hp) E (hcase p hp).1 (hcase p hp).2)
        (Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast (hP₁ p hp).one_le))
      refine hpt.trans ?_
      rw [← Finset.sum_filter_add_sum_filter_not P₁ (fun p => holTiltCutoff k < p)]
      have hhi : ∑ p ∈ P₁.filter (fun p => holTiltCutoff k < p),
          Real.log (p : ℝ) * (if holTiltCutoff k < p then
            12 * k / (p : ℝ) + 6 * (12 * k + 1) ^ 2 / (p : ℝ) ^ (3 / 2 : ℝ) else Real.exp (24 * k)) ≤
          12 * k * Real.log B₁ + 72 * k + 600 * (12 * k + 1) ^ 2 := by
        have heq : ∑ p ∈ P₁.filter (fun p => holTiltCutoff k < p),
            Real.log (p : ℝ) * (if holTiltCutoff k < p then
              12 * k / (p : ℝ) + 6 * (12 * k + 1) ^ 2 / (p : ℝ) ^ (3 / 2 : ℝ) else Real.exp (24 * k)) =
            (12 * k) * (∑ p ∈ P₁.filter (fun p => holTiltCutoff k < p), Real.log (p : ℝ) / (p : ℝ)) +
            (6 * (12 * k + 1) ^ 2) * (∑ p ∈ P₁.filter (fun p => holTiltCutoff k < p), Λ p / (p : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p hp => ?_
          obtain ⟨hp1, hgt⟩ := Finset.mem_filter.mp hp
          simp only [hgt, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_prime (hP₁ p hp1)]; ring
        rw [heq]
        have hsub1 : P₁.filter (fun p => holTiltCutoff k < p) ⊆ primeSet B₁ := fun p hp => by
          have hp1 := (Finset.mem_filter.mp hp).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hP₁ p hp1).two_le, Nat.le_floor (hP₁_le p hp1)⟩, hP₁ p hp1⟩
        have hs1 : ∑ p ∈ P₁.filter (fun p => holTiltCutoff k < p), Real.log (p : ℝ) / (p : ℝ) ≤ Real.log B₁ + 6 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun p hp _ =>
            div_nonneg (Real.log_nonneg (by exact_mod_cast (primeSet_prime B₁ p hp).one_le)) (Nat.cast_nonneg _)).trans
            (sum_log_div_prime_le hB₁)
        have hs2 : ∑ p ∈ P₁.filter (fun p => holTiltCutoff k < p), Λ p / (p : ℝ) ^ (3 / 2 : ℝ) ≤ 100 := by
          have hle := (summable_vonMangoldt_div_rpow (by norm_num : (1 : ℝ) < 3 / 2)).sum_le_tsum
            (P₁.filter (fun p => holTiltCutoff k < p)) fun _ _ =>
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          linarith [sum_vonMangoldt_rpow_le (c := 3 / 2) (by norm_num) le_rfl]
        nlinarith [show (0 : ℝ) ≤ 6 * (12 * k + 1) ^ 2 by positivity]
      have hlo : ∑ p ∈ P₁.filter (fun p => ¬holTiltCutoff k < p),
          Real.log (p : ℝ) * (if holTiltCutoff k < p then
            12 * k / (p : ℝ) + 6 * (12 * k + 1) ^ 2 / (p : ℝ) ^ (3 / 2 : ℝ) else Real.exp (24 * k)) ≤
          (holTiltCutoff k : ℝ) * Real.log (holTiltCutoff k : ℝ) * Real.exp (24 * k) := by
        have hcard : (P₁.filter (fun p => ¬holTiltCutoff k < p)).card ≤ holTiltCutoff k := by
          have hsub : P₁.filter (fun p => ¬holTiltCutoff k < p) ⊆ Finset.Icc 1 (holTiltCutoff k) := fun p hp =>
            Finset.mem_Icc.mpr ⟨(hP₁ p (Finset.mem_filter.mp hp).1).one_le, by have := (Finset.mem_filter.mp hp).2; omega⟩
          exact (Finset.card_le_card hsub).trans (by simp)
        have hM1 : (1 : ℝ) ≤ (holTiltCutoff k : ℝ) := by exact_mod_cast (by have := holTiltCutoff_ge_400 k; omega : 1 ≤ holTiltCutoff k)
        calc _ ≤ ∑ _p ∈ P₁.filter (fun p => ¬holTiltCutoff k < p), Real.log (holTiltCutoff k : ℝ) * Real.exp (24 * k) :=
              Finset.sum_le_sum fun p hp => by
                obtain ⟨hp1, hle⟩ := Finset.mem_filter.mp hp
                simp only [hle, ↓reduceIte]
                have hlp : Real.log (p : ℝ) ≤ Real.log (holTiltCutoff k : ℝ) :=
                  Real.log_le_log (by exact_mod_cast (hP₁ p hp1).pos) (by exact_mod_cast (by omega : p ≤ holTiltCutoff k))
                exact mul_le_mul_of_nonneg_right hlp (Real.exp_pos _).le
          _ = ((P₁.filter (fun p => ¬holTiltCutoff k < p)).card : ℝ) * (Real.log (holTiltCutoff k : ℝ) * Real.exp (24 * k)) := by simp
          _ ≤ (holTiltCutoff k : ℝ) * (Real.log (holTiltCutoff k : ℝ) * Real.exp (24 * k)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (Real.log_nonneg hM1) (Real.exp_pos _).le)
          _ = (holTiltCutoff k : ℝ) * Real.log (holTiltCutoff k : ℝ) * Real.exp (24 * k) := by ring
      dsimp only [C_sh]; linarith
    have hCsh_nn : 0 ≤ C_sh := by
      have hlogB : 0 ≤ Real.log B₁ := Real.log_nonneg (by linarith)
      have hM1 : (1 : ℝ) ≤ (holTiltCutoff k : ℝ) := by exact_mod_cast (by have := holTiltCutoff_ge_400 k; omega : 1 ≤ holTiltCutoff k)
      have hlogM : 0 ≤ Real.log (holTiltCutoff k : ℝ) := Real.log_nonneg hM1
      dsimp only [C_sh]; positivity
    calc |dirichletPolyShift X a|
        ≤ ∑ p ∈ P₁, Real.log (p : ℝ) * (D_prod * ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
            alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r)) :=
          habs_le.trans (Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hinner_p p hp)
            (Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast (hP₁ p hp).one_le)))
      _ = D_prod * ∑ p ∈ P₁, Real.log (p : ℝ) * ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
            alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ D_prod * C_sh := mul_le_mul_of_nonneg_left hsum_log hD_nn
      _ ≤ Real.exp (k ^ 2 * (∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + C_diag) * C_sh :=
          mul_le_mul_of_nonneg_right hD_le hCsh_nn
      _ = C_sh * Real.exp (k ^ 2 * (∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + C_diag) := mul_comm _ _
  exact ⟨hdiag_bd, hshift_bd⟩

/-! ## 3. General-`k` Discrete RH Holomorphic Product Tilt (`E_disc`) -/

/-- **General-`k` Discrete RH BFM Bound for `E_N(k P_{x_big}) · E_N(k Q_{sq, > M₀(k)})`:**
For any `k > 0` and Taylor-degree scale `C_N ≥ 1`, there exist `C_hd > 0` and
`T_hd ≥ exp (exp (exp 200))` such that under `RiemannHypothesis`, for all `T ≥ T_hd` and
`(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`, setting `N := ⌊C_N * L_2 T⌋₊`:
`E_disc T [‖E_N(k P_{x_big}) · E_N(k Q_{> M₀(k)})‖²] ≤ C_hd * δ ^ (-k²)`. -/
theorem general_k_hol_tilt_disc {k C_N : ℝ} (hk : 0 < k) (hCN : 1 ≤ C_N) :
    ∃ C_hd T_hd : ℝ, 0 < C_hd ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_hd ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_hd ≤ T →
        (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 →
        let N := ⌊C_N * L_2 T⌋₊
        let Q_gt : ℝ → ℂ := fun t => ∑ p ∈ primeIoc (holTiltCutoff k : ℝ) (Real.sqrt (x_big T)),
          c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        E_disc T (fun t =>
          ‖truncExp N ((k : ℂ) * P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
            truncExp N ((k : ℂ) * Q_gt t)‖ ^ 2) ≤ C_hd * δ ^ (-(k ^ 2))) := by
  obtain ⟨C_bfm, hCbfm, hbfm⟩ := bfm_shifted_moment_Ncount
  obtain ⟨T_N, hTN100, hTN⟩ := Ncount_lower_bound_of_RvM
  set C_diag : ℝ := 4 * (12 * k + 1) ^ 4
  set C_lo : ℝ := 72 * k + 600 * (12 * k + 1) ^ 2 +
    (holTiltCutoff k : ℝ) * Real.log (holTiltCutoff k : ℝ) * Real.exp (24 * k)
  set L2_req : ℝ := max (4 * C_N + 10) (C_lo + 10)
  set T_hd : ℝ := max (max T_N (Real.exp (Real.exp (Real.exp 200)))) (Real.exp (Real.exp L2_req))
  set C_exp : ℝ := Real.exp (5850 * k ^ 2 + C_diag)
  set C_hd : ℝ := (1 + 20 * ((12 * k + 1) / Real.pi + C_bfm)) * C_exp
  refine ⟨C_hd, T_hd, by positivity, (le_max_right _ _).trans (le_max_left _ _),
    fun hRH {T δ} hT hδ_lb hδ_ub => ?_⟩
  intro N Q_gt
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTN_T : T_N ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT_L2 : Real.exp (Real.exp L2_req) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, hL2_31, hlogx, _, _, hx2, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hδ_pos, _, _, _, hZ1, _, _⟩ := large_lambda_Z_and_err_le hT200 hδ_lb hδ_ub ⟨le_rfl, by linarith⟩
  have hT100 : 100 ≤ T := hTN100.trans hTN_T
  have hL2_req_le : L2_req ≤ L_2 T := by
    have h1 : Real.exp L2_req ≤ Real.log T := by
      rw [← Real.log_exp (Real.exp L2_req)]; exact Real.log_le_log (Real.exp_pos _) hT_L2
    unfold L_2; rw [← Real.log_exp L2_req]; exact Real.log_le_log (Real.exp_pos _) h1
  set P₁ := primeSet (x_big T)
  set P₂ := primeIoc (holTiltCutoff k : ℝ) (Real.sqrt (x_big T))
  set B₁ : ℕ := ⌊x_big T⌋₊
  have hB1 : 1 ≤ B₁ := Nat.le_floor (by norm_cast; linarith)
  have hB1_2 : 2 ≤ B₁ := Nat.le_floor hx2
  set X₁ : ℕ := B₁ ^ N
  set X : ℕ := X₁ * X₁
  have hX1 : 1 ≤ X := Nat.mul_pos (pow_pos hB1 N) (pow_pos hB1 N)
  have hN_pos : 1 ≤ N := Nat.le_floor (by norm_cast; nlinarith only [hCN, hL2_huge])
  have hX2 : 2 ≤ X := (hB1_2.trans (Nat.le_self_pow (by omega) B₁)).trans (Nat.le_mul_of_pos_right X₁ (pow_pos hB1 N))
  have hP₂_sub : P₂ ⊆ P₁ := fun p hp => by
    obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hpsq : (p : ℝ) ≤ Real.sqrt (x_big T) :=
      le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hIoc).2) (Nat.floor_le (Real.sqrt_nonneg _))
    have hpx : (p : ℝ) ≤ x_big T := hpsq.trans (by rw [Real.sqrt_le_left (by linarith)]; nlinarith)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor hpx⟩, hpr⟩
  have hP₁B : ∀ p ∈ P₁, p ≤ B₁ := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hP₂B : ∀ p ∈ P₂, p ^ 2 ≤ B₁ := fun p hp => by
    have hpsq : (p : ℝ) ≤ Real.sqrt (x_big T) :=
      le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg _))
    have hp2 : ((p ^ 2 : ℕ) : ℝ) ≤ x_big T := by
      have := (Real.le_sqrt (Nat.cast_nonneg p) (by linarith)).mp hpsq; simpa [Nat.cast_pow] using this
    exact Nat.le_floor hp2
  have hX1_sm : ∀ n, isSmoothOn P₁ n → n.primeFactorsList.length ≤ N → n ≤ X₁ := fun n hs hl =>
    smooth_len_le_pow hP₁B hB1 hs hl
  have hX2_sm : ∀ q, isSmoothOn P₂ q → q.primeFactorsList.length ≤ N → q ^ 2 ≤ X₁ := fun q hs hl => by
    have hq_ne : q ≠ 0 := by have := hs.1; omega
    have hfac : ∀ p ∈ q.primeFactors, p ^ 2 ≤ B₁ := fun p hp => hP₂B p (hs.2 p hp)
    have hnat : q ^ 2 = ∏ p ∈ q.primeFactors, (p ^ 2) ^ (q.factorization p) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hq_ne, Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun p _ => by rw [← pow_mul, ← pow_mul, mul_comm]
    calc q ^ 2 = ∏ p ∈ q.primeFactors, (p ^ 2) ^ (q.factorization p) := hnat
      _ ≤ ∏ p ∈ q.primeFactors, B₁ ^ (q.factorization p) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp => Nat.pow_le_pow_left (hfac p hp) _
      _ = B₁ ^ q.primeFactorsList.length := by rw [Finset.prod_pow_eq_pow_sum, primeFactorsList_length_eq_sum_factorization]
      _ ≤ B₁ ^ N := Nat.pow_le_pow_right hB1 hl
  set c₁' : ℕ → ℂ := fun p => ((2 * k : ℝ) : ℂ) * c_prime (x_big T) δ p
  set c₂' : ℕ → ℂ := fun p => ((2 * k : ℝ) : ℂ) * c_primeSq (x_big T) δ p
  set a₁ := blockExpCoeff P₁ (1 / 2) N c₁'
  set a₂ := sqBlockExpCoeff P₂ (1 / 2) N c₂'
  set a := dirichletConv a₁ a₂
  have ha1_X : ∀ n, X₁ < n → a₁ n = 0 := fun n hgt => by
    unfold a₁ blockExpCoeff; rw [ite_eq_right_iff]; exact fun hc => absurd (hX1_sm n hc.1 hc.2) (not_le.mpr hgt)
  have ha2_X : ∀ n, X₁ < n → a₂ n = 0 := fun n hgt => by
    unfold a₂ sqBlockExpCoeff; rw [ite_eq_right_iff]
    rintro ⟨q, rfl, hq1, hq2⟩; exact absurd (hX2_sm q hq1 hq2) (not_le.mpr hgt)
  have hc₁ : ∀ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ≤ 12 := fun p hp =>
    norm_c_prime_le_twelve (primeSet_prime _ p hp)
      (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith)))
      hδ_pos hZ1
  have hc₂ : ∀ p ∈ P₂, holTiltCutoff k < p ∧ ‖c_primeSq (x_big T) δ p‖ ≤ 6 := fun p hp => by
    have hIoc := (Finset.mem_filter.mp hp).1
    refine ⟨by have := (Finset.mem_Ioc.mp hIoc).1; rwa [Nat.floor_natCast] at this,
      norm_c_primeSq_le_six (primeIoc_prime _ _ p hp)
        (le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hIoc).2) (Nat.floor_le (Real.sqrt_nonneg _))) hx2 hδ_pos hZ1⟩
  obtain ⟨hdiag, hshift⟩ := dirichletPolyDiag_and_shift_prod_tilt_k_le hk (primeSet_prime _) hP₂_sub hx2
    (fun p hp => le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith)))
    N X (c_prime (x_big T) δ) (c_primeSq (x_big T) δ) hc₁ hc₂
  have hvar := variance_x_big_le hT200 hδ_lb hδ_ub
  have hδ_eq : Real.exp (k ^ 2 * L_delta δ) = δ ^ (-(k ^ 2)) := by
    rw [Real.rpow_def_of_pos hδ_pos]; congr 1; simp only [L_delta, one_div, Real.log_inv]; ring
  have hexp_δ : Real.exp (k ^ 2 * (∑ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ)) + C_diag) ≤
      C_exp * δ ^ (-(k ^ 2)) := by
    have hmul : k ^ 2 * (∑ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ)) ≤ k ^ 2 * (L_delta δ + 5850) :=
      mul_le_mul_of_nonneg_left hvar (sq_nonneg k)
    calc _ ≤ Real.exp (5850 * k ^ 2 + C_diag + k ^ 2 * L_delta δ) := Real.exp_le_exp.mpr (by linarith)
      _ = C_exp * δ ^ (-(k ^ 2)) := by rw [Real.exp_add, hδ_eq]
  have hdiag_δ : dirichletPolyDiag X a ≤ C_exp * δ ^ (-(k ^ 2)) := hdiag.trans hexp_δ
  have hshift_coeff : 12 * k * Real.log (x_big T) + 72 * k + 600 * (12 * k + 1) ^ 2 +
      (holTiltCutoff k : ℝ) * Real.log (holTiltCutoff k : ℝ) * Real.exp (24 * k) ≤ (12 * k + 1) * L_T T := by
    have hlogx_le : Real.log (x_big T) ≤ L_T T := by
      rw [hlogx]; exact div_le_self hLT_pos.le (one_le_pow₀ (by linarith only [hL2_huge]))
    have hClo_le : C_lo ≤ L_T T := by
      have h1 : C_lo ≤ L_2 T := by linarith only [le_max_right (4 * C_N + 10) (C_lo + 10), hL2_req_le]
      have h2 : L_2 T ≤ L_T T := by
        have h1' : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
        have h2' : L_2 T ≤ (L_2 T) ^ 31 := by simpa using pow_le_pow_right₀ h1' (by norm_num : 1 ≤ 31)
        linarith only [h2', hL2_31]
      linarith only [h1, h2]
    have hClo_def : C_lo = 72 * k + 600 * (12 * k + 1) ^ 2 +
        (holTiltCutoff k : ℝ) * Real.log (holTiltCutoff k : ℝ) * Real.exp (24 * k) := rfl
    nlinarith only [hk, hlogx_le, hClo_le, hClo_def]
  have hshift_δ : |dirichletPolyShift X a| ≤ (12 * k + 1) * L_T T * (C_exp * δ ^ (-(k ^ 2))) :=
    hshift.trans (mul_le_mul hshift_coeff hexp_δ (Real.exp_pos _).le (by positivity))
  have hX_len : (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T * L_T T := by
    have hN_le : (N : ℝ) ≤ C_N * L_2 T := Nat.floor_le (by positivity)
    have hB_le : (B₁ : ℝ) ≤ x_big T := Nat.floor_le (by linarith)
    have hX_le_pow : (X : ℝ) ≤ (x_big T) ^ (2 * N) := by
      dsimp only [X, X₁]; push_cast; rw [← pow_add, show N + N = 2 * N by ring]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le (2 * N)
    have hlogX_half : Real.log (X : ℝ) ≤ (1 / 2 : ℝ) * L_T T := by
      calc Real.log (X : ℝ) ≤ Real.log ((x_big T) ^ (2 * N)) := Real.log_le_log (by exact_mod_cast hX1) hX_le_pow
        _ = (2 * (N : ℝ)) * Real.log (x_big T) := by rw [Real.log_pow]; push_cast; ring
        _ ≤ (2 * C_N * L_2 T) * (L_T T / (L_2 T) ^ 12) := by
            rw [hlogx]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (2 * C_N / (L_2 T) ^ 11) * L_T T := by field_simp [hL2_pos.ne']
        _ ≤ (1 / 2 : ℝ) * L_T T := by
            refine mul_le_mul_of_nonneg_right ?_ hLT_pos.le
            rw [div_le_iff₀ (pow_pos hL2_pos 11)]
            have h1 : 4 * C_N ≤ L_2 T := by linarith [le_max_left (4 * C_N + 10) (C_lo + 10), hL2_req_le]
            have h2 : L_2 T ≤ (L_2 T) ^ 11 := by simpa using pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : 1 ≤ 11)
            linarith
    have hX_le_div : (X : ℝ) ≤ T / (4 * L_T T) := by
      rw [le_div_iff₀ (by positivity)]
      have hlog4L : Real.log (4 * L_T T) ≤ (1 / 2 : ℝ) * L_T T := by
        have h1 : Real.log (4 * L_T T) = Real.log 4 + L_2 T := by rw [Real.log_mul (by norm_num) hLT_pos.ne']; rfl
        have hlog4 : Real.log 4 ≤ 2 := by
          have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
          linarith [Real.log_two_lt_d9]
        have h2L2 : 2 * L_2 T + 4 ≤ L_T T := by
          have h2' : (L_2 T) ^ 2 ≤ (L_2 T) ^ 31 := pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : 2 ≤ 31)
          nlinarith only [hL2_huge, h2', hL2_31]
        linarith
      have hsum_log : Real.log ((X : ℝ) * (4 * L_T T)) ≤ Real.log T := by
        rw [Real.log_mul (by exact_mod_cast hX1 : (0 : ℝ) < (X : ℝ)).ne' (by positivity)]
        unfold L_T at hlogX_half hlog4L ⊢; linarith only [hlogX_half, hlog4L]
      have h2 := Real.exp_le_exp.mpr hsum_log
      rwa [Real.exp_log (mul_pos (by exact_mod_cast hX1 : (0 : ℝ) < (X : ℝ)) (by positivity)), Real.exp_log hT_pos] at h2
    have hlogXT : Real.log ((X : ℝ) * T) ≤ 2 * L_T T := by
      rw [Real.log_mul (by exact_mod_cast hX1 : (0 : ℝ) < (X : ℝ)).ne' hT_pos.ne']; unfold L_T at *; linarith
    have hsq : (Real.log ((X : ℝ) * T)) ^ 2 ≤ 4 * (L_T T) ^ 2 := by
      have hnn : 0 ≤ Real.log ((X : ℝ) * T) :=
        Real.log_nonneg (by nlinarith only [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX1, hT100])
      have := pow_le_pow_left₀ hnn hlogXT 2; linarith only [this]
    calc (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ (T / (4 * L_T T)) * (4 * (L_T T) ^ 2) :=
          mul_le_mul hX_le_div hsq (sq_nonneg _) (by positivity)
      _ = T * L_T T := by field_simp [hLT_pos.ne']
  have hbfm_hi := (abs_le.mp (hbfm hRH X T a hX2 (by linarith))).2
  have hsum_eq : ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) *
          ‖truncExp N ((k : ℂ) * P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)) *
            truncExp N ((k : ℂ) * Q_gt ρ.im)‖ ^ 2 =
      ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hnt : Zeta23.IsNontrivialZero ρ := ((Zeta23.zerosIn_finite T (2 * T)).mem_toFinset.mp hρ).1
    have hre : ρ.re = 1 / 2 := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ hnt
    have hρ_eq : ρ = (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) := by apply Complex.ext <;> simp [hre]
    congr 1
    rw [dirichletPolyAt_dirichletConv le_rfl ha1_X ha2_X ρ,
      dirichletPolyAt_blockExp_eq (primeSet_prime _) (1 / 2) N X₁ c₁' ρ hX1_sm,
      dirichletPolyAt_sqBlockExp_eq (primeIoc_prime _ _) (1 / 2) N X₁ c₂' ρ hX2_sm]
    conv_rhs => rw [hρ_eq]
    have hP_eq : ((1 / 2 : ℝ) : ℂ) * ∑ p ∈ P₁, c₁' p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)) =
        (k : ℂ) * P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) := by
      unfold P_x; simp only [c₁', Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; push_cast; ring
    have hQ_eq : ((1 / 2 : ℝ) : ℂ) * ∑ p ∈ P₂, c₂' p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)) =
        (k : ℂ) * Q_gt ρ.im := by
      dsimp only [Q_gt]; simp only [c₂', Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; push_cast; ring
    rw [hP_eq, hQ_eq]
  have hN_lb : T * L_T T / 20 ≤ (Zeta23.Ncount T (2 * T) : ℝ) := hTN hTN_T
  have hN_pos : 0 < (Zeta23.Ncount T (2 * T) : ℝ) := lt_of_lt_of_le (by positivity) hN_lb
  have hshift_term : -(T / Real.pi) * dirichletPolyShift X a ≤
      ((12 * k + 1) / Real.pi) * (T * L_T T) * (C_exp * δ ^ (-(k ^ 2))) := by
    have h1 : -(T / Real.pi) * dirichletPolyShift X a ≤ (T / Real.pi) * |dirichletPolyShift X a| := by
      have hm := mul_le_mul_of_nonneg_left (neg_le_abs (dirichletPolyShift X a)) (div_nonneg hT_pos.le Real.pi_pos.le)
      linarith only [hm]
    have h2 : (T / Real.pi) * |dirichletPolyShift X a| ≤
        (T / Real.pi) * ((12 * k + 1) * L_T T * (C_exp * δ ^ (-(k ^ 2)))) :=
      mul_le_mul_of_nonneg_left hshift_δ (by positivity)
    linarith only [h1, h2, show (T / Real.pi) * ((12 * k + 1) * L_T T * (C_exp * δ ^ (-(k ^ 2)))) =
      ((12 * k + 1) / Real.pi) * (T * L_T T) * (C_exp * δ ^ (-(k ^ 2))) by ring]
  have herr_term : C_bfm * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 * dirichletPolyDiag X a ≤
      C_bfm * (T * L_T T) * (C_exp * δ ^ (-(k ^ 2))) := by
    calc C_bfm * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 * dirichletPolyDiag X a
        = C_bfm * ((X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2) * dirichletPolyDiag X a := by ring
      _ ≤ C_bfm * (T * L_T T) * (C_exp * δ ^ (-(k ^ 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hX_len hCbfm.le) hdiag_δ (dirichletPolyDiag_nonneg X a) (by positivity)
  have hmain_term : (Zeta23.Ncount T (2 * T) : ℝ) * dirichletPolyDiag X a ≤
      (Zeta23.Ncount T (2 * T) : ℝ) * (C_exp * δ ^ (-(k ^ 2))) :=
    mul_le_mul_of_nonneg_left hdiag_δ hN_pos.le
  unfold E_disc
  rw [hsum_eq, div_le_iff₀ hN_pos]
  have htot : ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
      ((Zeta23.Ncount T (2 * T) : ℝ) + ((12 * k + 1) / Real.pi + C_bfm) * (T * L_T T)) * (C_exp * δ ^ (-(k ^ 2))) := by
    have hsum3 : (Zeta23.Ncount T (2 * T) : ℝ) * (C_exp * δ ^ (-(k ^ 2))) +
        ((12 * k + 1) / Real.pi) * (T * L_T T) * (C_exp * δ ^ (-(k ^ 2))) +
        C_bfm * (T * L_T T) * (C_exp * δ ^ (-(k ^ 2))) =
        ((Zeta23.Ncount T (2 * T) : ℝ) + ((12 * k + 1) / Real.pi + C_bfm) * (T * L_T T)) * (C_exp * δ ^ (-(k ^ 2))) := by ring
    linarith only [hbfm_hi, hmain_term, hshift_term, herr_term, hsum3]
  have hcoef : (Zeta23.Ncount T (2 * T) : ℝ) + ((12 * k + 1) / Real.pi + C_bfm) * (T * L_T T) ≤
      (1 + 20 * ((12 * k + 1) / Real.pi + C_bfm)) * (Zeta23.Ncount T (2 * T) : ℝ) := by
    have hTL : T * L_T T ≤ 20 * (Zeta23.Ncount T (2 * T) : ℝ) := by linarith only [hN_lb]
    nlinarith only [hTL, show (0 : ℝ) ≤ (12 * k + 1) / Real.pi + C_bfm by positivity]
  calc ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2
      ≤ ((1 + 20 * ((12 * k + 1) / Real.pi + C_bfm)) * (Zeta23.Ncount T (2 * T) : ℝ)) * (C_exp * δ ^ (-(k ^ 2))) :=
        htot.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
    _ = C_hd * δ ^ (-(k ^ 2)) * (Zeta23.Ncount T (2 * T) : ℝ) := by dsimp only [C_hd]; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `general_k_hol_tilt_disc` instantiates cleanly at `k = 1, C_N = 1000`. -/
example : ∃ C_hd T_hd : ℝ, 0 < C_hd ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_hd := by
  obtain ⟨C_hd, T_hd, hC, hT, _⟩ := general_k_hol_tilt_disc (k := 1) (C_N := 1000) one_pos (by norm_num)
  exact ⟨C_hd, T_hd, hC, hT⟩

end MultiscaleBulk.B2Collapse
