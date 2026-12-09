/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Finite-Circle Uniform Ensemble Averaging for Split-Double Zeros (`MultiscaleBulk` Thm. 4(1))

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) finite-ensemble orthogonality
engine underlying Paper B2-5 Theorem 4(1) (`MultiscaleBulk` Thm. 4(1)):
- `splitPowerSum`: explicit exponential power sum of `N_s` single zeros `θ_j` and `K` double-zero
  pairs split by `± π η / N` around centers `φ_m` (`N = N_s + 2 K`);
- `sum_roots_of_unity_eq_zero`: exact root-of-unity orthogonality on `Fin M` for `¬ (M ∣ k)`;
- `ensemble_avg_normSq_splitPowerSum`: genuine uniform finite-ensemble average over
  `Ω = (Fin N_s → Fin M) × (Fin K → Fin M)` proving that the normalized expected spectral form
  factor equals `(N_s + 4 K cos²(π k η / N)) / N = splitEnsembleFormFactor N_s K k η`!
-/

namespace MultiscaleBulk.Obstructions

open Finset

/-- Exponential power sum `S_N(k; η)` for `N_s` simple zeros `θ` and `K` double zeros `φ`
each split symmetrically by `± π η / N`, where `N = N_s + 2 K`. -/
noncomputable def splitPowerSum {N_s K : ℕ} (θ : Fin N_s → ℝ) (φ : Fin K → ℝ)
    (k : ℤ) (η : ℝ) : ℂ :=
  let N : ℕ := N_s + 2 * K
  let δ : ℝ := Real.pi * η / (N : ℝ)
  (∑ j : Fin N_s, Complex.exp (Complex.I * (k : ℂ) * (θ j : ℂ))) +
  (∑ m : Fin K,
    (Complex.exp (Complex.I * (k : ℂ) * ((φ m + δ : ℝ) : ℂ)) +
     Complex.exp (Complex.I * (k : ℂ) * ((φ m - δ : ℝ) : ℂ))))

/-- Double-zero center power sum `P_dbl(k) = ∑_{m=1}^K exp(i k φ_m)`. -/
noncomputable def doubleZeroSum {K : ℕ} (φ : Fin K → ℝ) (k : ℤ) : ℂ :=
  ∑ m : Fin K, Complex.exp (Complex.I * (k : ℂ) * (φ m : ℂ))

/-- Exact Euler cosine identity `e^{i (a + b)} + e^{i (a - b)} = 2 cos(b) e^{i a}`. -/
lemma cexp_add_sub_eq_two_cos_mul (a b : ℝ) :
    Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) +
    Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) =
      (2 * Real.cos b : ℂ) * Complex.exp (Complex.I * (a : ℂ)) := by
  have h1 : Complex.I * ((a + b : ℝ) : ℂ) = Complex.I * (a : ℂ) + (b : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : Complex.I * ((a - b : ℝ) : ℂ) = Complex.I * (a : ℂ) + (-(b : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_add]
  have hcos : Complex.exp ((b : ℂ) * Complex.I) + Complex.exp ((-(b : ℂ)) * Complex.I) =
      2 * Complex.cos (b : ℂ) := by
    rw [Complex.cos]; field_simp
  rw [hcos, Complex.ofReal_cos]
  ring

/-- Exact closed form of `splitPowerSum` in terms of single-zero and double-zero sums:
`S_N(k; η) = ∑_j e^{i k θ_j} + 2 cos(π (k / N) η) ∑_m e^{i k φ_m}`. -/
lemma splitPowerSum_eq_add_two_cos {N_s K : ℕ} (θ : Fin N_s → ℝ) (φ : Fin K → ℝ)
    (k : ℤ) (η : ℝ) :
    let N : ℕ := N_s + 2 * K
    splitPowerSum θ φ k η =
      (∑ j : Fin N_s, Complex.exp (Complex.I * (k : ℂ) * (θ j : ℂ))) +
      (2 * Real.cos (Real.pi * ((k : ℝ) / N) * η) : ℂ) * doubleZeroSum φ k := by
  dsimp only
  set N : ℕ := N_s + 2 * K
  set δ : ℝ := Real.pi * η / (N : ℝ)
  unfold splitPowerSum doubleZeroSum
  dsimp only
  have hterm : ∀ m : Fin K,
      Complex.exp (Complex.I * (k : ℂ) * ((φ m + δ : ℝ) : ℂ)) +
      Complex.exp (Complex.I * (k : ℂ) * ((φ m - δ : ℝ) : ℂ)) =
        (2 * Real.cos (Real.pi * ((k : ℝ) / N) * η) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (φ m : ℂ)) := by
    intro m
    have ha : Complex.I * (k : ℂ) * ((φ m + δ : ℝ) : ℂ) =
        Complex.I * (((k : ℝ) * φ m + (k : ℝ) * δ : ℝ) : ℂ) := by push_cast; ring
    have hb : Complex.I * (k : ℂ) * ((φ m - δ : ℝ) : ℂ) =
        Complex.I * (((k : ℝ) * φ m - (k : ℝ) * δ : ℝ) : ℂ) := by push_cast; ring
    have hc : Complex.I * (((k : ℝ) * φ m : ℝ) : ℂ) =
        Complex.I * (k : ℂ) * (φ m : ℂ) := by push_cast; ring
    have harg : (k : ℝ) * δ = Real.pi * ((k : ℝ) / N) * η := by dsimp [δ]; ring
    rw [ha, hb, cexp_add_sub_eq_two_cos_mul, hc, harg]
  dsimp only [δ, N] at hterm
  simp_rw [hterm, ← Finset.mul_sum]; rfl

/-- Exact ensemble-averaged spectral form factor `E[S_N(k; η)]` for the independent-phase
split-double ensemble (`N = N_s + 2 K`, `p_dbl = 2 K / N`):
`(N_s + 4 K cos²(π (k / N) η)) / N`. -/
noncomputable def splitEnsembleFormFactor (N_s K : ℕ) (k : ℤ) (η : ℝ) : ℝ :=
  let N : ℕ := N_s + 2 * K
  ((N_s : ℝ) + 4 * (K : ℝ) * Real.cos (Real.pi * ((k : ℝ) / N) * η) ^ 2) / (N : ℝ)

/-- Uniform grid phase on the circle `S^1`: `gridPhase M m = 2 π m / M`. -/
noncomputable def gridPhase (M : ℕ) (m : Fin M) : ℝ :=
  2 * Real.pi * (m : ℝ) / (M : ℝ)

/-- Geometric sum orthogonality on `Fin M`: for `¬ (M ∣ k)`, `∑_{m : Fin M} exp(2πi k m / M) = 0`. -/
lemma sum_roots_of_unity_eq_zero {M : ℕ} {k : ℤ} (hM : 0 < M) (hk : ¬ ((M : ℤ) ∣ k)) :
    ∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ)) = 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ))
  have hterm : ∀ m : Fin M,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ)) = ζ ^ (m : ℕ) := by
    intro m; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun m => ζ ^ m) M]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hrat : (k : ℂ) / (M : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi_ne
      calc (2 * Real.pi * Complex.I) * ((k : ℂ) / (M : ℂ))
          = 2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
    have hk_eq : (k : ℂ) = (M : ℂ) * (n : ℂ) := by
      rw [div_eq_iff hM_ne] at hrat; rw [hrat, mul_comm]
    have hk_int : k = (M : ℤ) * n := by exact_mod_cast hk_eq
    exact hk ⟨n, hk_int⟩
  rw [geom_sum_eq hζ_ne]
  have hζM : ζ ^ M = 1 := by
    rw [← Complex.exp_nat_mul]
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have harg : (M : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hM_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [hζM, sub_self, zero_div]

private lemma sum_grid_cexp_eq_zero {M : ℕ} {k : ℤ} (hM : 0 < M) (hk : ¬ ((M : ℤ) ∣ k)) :
    ∑ m : Fin M, Complex.exp (Complex.I * (k : ℂ) * (gridPhase M m : ℂ)) = 0 := by
  have hrew : ∀ m : Fin M,
      Complex.I * (k : ℂ) * (gridPhase M m : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (M : ℂ) := by
    intro m; unfold gridPhase; push_cast; ring
  simp_rw [hrew]
  exact sum_roots_of_unity_eq_zero hM hk

private lemma sum_pi_cexp_eq_zero {n M : ℕ} {k : ℤ} (hM : 0 < M) (hk : ¬ ((M : ℤ) ∣ k))
    (j : Fin n) :
    ∑ θ : Fin n → Fin M, Complex.exp (Complex.I * (k : ℂ) * (gridPhase M (θ j) : ℂ)) = 0 := by
  let e := Equiv.piSplitAt j (fun _ : Fin n => Fin M)
  rw [Fintype.sum_equiv e _ (fun p => Complex.exp (Complex.I * (k : ℂ) * (gridPhase M p.1 : ℂ)))
    (fun θ => by simp [e])]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ m : Fin M,
      ∑ _r : ∀ i : {i : Fin n // i ≠ j}, Fin M,
        Complex.exp (Complex.I * (k : ℂ) * (gridPhase M m : ℂ)) =
      (Fintype.card (∀ i : {i : Fin n // i ≠ j}, Fin M) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (gridPhase M m : ℂ)) := by
    intro m; simp [Finset.sum_const, nsmul_eq_mul]
  simp_rw [h1, ← Finset.mul_sum, sum_grid_cexp_eq_zero hM hk, mul_zero]

private lemma sum_pi_cexp_offdiag_eq_zero {n M : ℕ} {k : ℤ} (hM : 0 < M) (hk : ¬ ((M : ℤ) ∣ k))
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    ∑ θ : Fin n → Fin M,
      Complex.exp (Complex.I * (k : ℂ) * (gridPhase M (θ j₁) : ℂ)) *
        star (Complex.exp (Complex.I * (k : ℂ) * (gridPhase M (θ j₂) : ℂ))) = 0 := by
  let e := Equiv.piSplitAt j₁ (fun _ : Fin n => Fin M)
  rw [Fintype.sum_equiv e _
    (fun p => Complex.exp (Complex.I * (k : ℂ) * (gridPhase M p.1 : ℂ)) *
      star (Complex.exp (Complex.I * (k : ℂ) * (gridPhase M (p.2 ⟨j₂, hne.symm⟩) : ℂ))))
    (fun θ => by simp [e])]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_grid_cexp_eq_zero hM hk, zero_mul]

private lemma ofReal_norm_sq_eq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = star z * z := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rfl

private lemma sum_pi_normSq_powerSum {n M : ℕ} {k : ℤ} (hM : 0 < M) (hk : ¬ ((M : ℤ) ∣ k)) :
    ∑ θ : Fin n → Fin M,
      (‖∑ j : Fin n, Complex.exp (Complex.I * (k : ℂ) * (gridPhase M (θ j) : ℂ))‖ ^ 2 : ℂ) =
      (n : ℂ) * (M : ℂ) ^ n := by
  have hnorm : ∀ θ : Fin n → Fin M,
      (‖∑ j : Fin n, Complex.exp (Complex.I * (k : ℂ) * (gridPhase M (θ j) : ℂ))‖ ^ 2 : ℂ) =
      ∑ j₁ : Fin n, ∑ j₂ : Fin n,
        Complex.exp (Complex.I * (k : ℂ) * (gridPhase M (θ j₁) : ℂ)) *
          star (Complex.exp (Complex.I * (k : ℂ) * (gridPhase M (θ j₂) : ℂ))) := by
    intro θ
    rw [ofReal_norm_sq_eq, mul_comm, star_sum, Finset.sum_mul]
    congr 1; ext j₁; rw [Finset.mul_sum]
  simp_rw [hnorm]
  rw [Finset.sum_comm]
  have hinner : ∀ j₁ : Fin n,
      ∑ θ : Fin n → Fin M, ∑ j₂ : Fin n,
        Complex.exp (Complex.I * (k : ℂ) * (gridPhase M (θ j₁) : ℂ)) *
          star (Complex.exp (Complex.I * (k : ℂ) * (gridPhase M (θ j₂) : ℂ))) =
      (M : ℂ) ^ n := by
    intro j₁
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j₁]
    · have hdiag : ∀ θ : Fin n → Fin M,
          Complex.exp (Complex.I * (k : ℂ) * (gridPhase M (θ j₁) : ℂ)) *
            star (Complex.exp (Complex.I * (k : ℂ) * (gridPhase M (θ j₁) : ℂ))) = 1 := by
        intro θ
        have harg : Complex.I * (k : ℂ) * (gridPhase M (θ j₁) : ℂ) =
            (((k : ℝ) * gridPhase M (θ j₁) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, mul_comm, ← ofReal_norm_sq_eq, Complex.norm_exp_ofReal_mul_I]; norm_num
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow]
    · intro j₂ _ hne
      exact sum_pi_cexp_offdiag_eq_zero hM hk hne.symm
    · intro h; exact absurd (Finset.mem_univ j₁) h
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Genuine Finite-Ensemble Form-Factor Identity (via `sum_roots_of_unity_eq_zero`):**
Averaging `‖splitPowerSum (gridPhase M ∘ θ) (gridPhase M ∘ φ) k η‖² / N` uniformly over all
`M^{N_s + K}` independent discrete circle phases `(θ, φ) ∈ (Fin N_s → Fin M) × (Fin K → Fin M)`
with `¬ (M ∣ k)` yields EXACTLY `splitEnsembleFormFactor N_s K k η`! -/
theorem ensemble_avg_normSq_splitPowerSum {N_s K M : ℕ} {k : ℤ} {η : ℝ}
    (_hN : 0 < N_s + 2 * K) (hM : 0 < M) (hk : ¬ ((M : ℤ) ∣ k)) :
    let Ω := (Fin N_s → Fin M) × (Fin K → Fin M)
    (((Fintype.card Ω : ℝ)⁻¹ *
      ∑ ω : Ω, ‖splitPowerSum (gridPhase M ∘ ω.1) (gridPhase M ∘ ω.2) k η‖ ^ 2) /
        ((N_s + 2 * K : ℕ) : ℝ)) =
      splitEnsembleFormFactor N_s K k η := by
  dsimp only
  set N : ℕ := N_s + 2 * K
  set c : ℝ := 2 * Real.cos (Real.pi * ((k : ℝ) / N) * η)
  set A : (Fin N_s → Fin M) → ℂ :=
    fun θ => ∑ j : Fin N_s, Complex.exp (Complex.I * (k : ℂ) * (gridPhase M (θ j) : ℂ))
  set B : (Fin K → Fin M) → ℂ :=
    fun φ => ∑ m : Fin K, Complex.exp (Complex.I * (k : ℂ) * (gridPhase M (φ m) : ℂ))
  have hsum_A_zero : ∑ θ : Fin N_s → Fin M, A θ = 0 := by
    dsimp [A]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => sum_pi_cexp_eq_zero hM hk j
  have hsum_B_zero : ∑ φ : Fin K → Fin M, B φ = 0 := by
    dsimp [B]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun m _ => sum_pi_cexp_eq_zero hM hk m
  have hsum_C : ∑ ω : (Fin N_s → Fin M) × (Fin K → Fin M),
      (‖splitPowerSum (gridPhase M ∘ ω.1) (gridPhase M ∘ ω.2) k η‖ ^ 2 : ℂ) =
      ((M : ℂ) ^ N_s * (M : ℂ) ^ K) * ((N_s : ℂ) + (c : ℂ) ^ 2 * (K : ℂ)) := by
    have hexp : ∀ ω : (Fin N_s → Fin M) × (Fin K → Fin M),
        (‖splitPowerSum (gridPhase M ∘ ω.1) (gridPhase M ∘ ω.2) k η‖ ^ 2 : ℂ) =
        (‖A ω.1‖ ^ 2 : ℂ) + (c : ℂ) ^ 2 * (‖B ω.2‖ ^ 2 : ℂ) +
          (c : ℂ) * (A ω.1 * star (B ω.2)) + (c : ℂ) * (star (A ω.1) * B ω.2) := by
      intro ω
      have hsp : splitPowerSum (gridPhase M ∘ ω.1) (gridPhase M ∘ ω.2) k η =
          A ω.1 + (c : ℂ) * B ω.2 := by
        have h := splitPowerSum_eq_add_two_cos (gridPhase M ∘ ω.1) (gridPhase M ∘ ω.2) k η
        dsimp only at h
        rw [h]; dsimp [A, B, c, N, doubleZeroSum, Function.comp_def]; push_cast; rfl
      rw [hsp, ofReal_norm_sq_eq, ofReal_norm_sq_eq, ofReal_norm_sq_eq]
      simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have h1 : ∑ ω : (Fin N_s → Fin M) × (Fin K → Fin M), (‖A ω.1‖ ^ 2 : ℂ) =
        (M : ℂ) ^ K * ((N_s : ℂ) * (M : ℂ) ^ N_s) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
      rw [sum_pi_normSq_powerSum hM hk]
    have h2 : ∑ ω : (Fin N_s → Fin M) × (Fin K → Fin M), (c : ℂ) ^ 2 * (‖B ω.2‖ ^ 2 : ℂ) =
        (c : ℂ) ^ 2 * ((M : ℂ) ^ N_s * ((K : ℂ) * (M : ℂ) ^ K)) := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      dsimp only [B]
      simp_rw [sum_pi_normSq_powerSum hM hk, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have h3 : ∑ ω : (Fin N_s → Fin M) × (Fin K → Fin M), (c : ℂ) * (A ω.1 * star (B ω.2)) = 0 := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, hsum_A_zero, zero_mul, mul_zero]
    have h4 : ∑ ω : (Fin N_s → Fin M) × (Fin K → Fin M), (c : ℂ) * (star (A ω.1) * B ω.2) = 0 := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hsum_B_zero, mul_zero, Finset.sum_const_zero, mul_zero]
    rw [h1, h2, h3, h4]; ring
  have hsum_R : ∑ ω : (Fin N_s → Fin M) × (Fin K → Fin M),
      ‖splitPowerSum (gridPhase M ∘ ω.1) (gridPhase M ∘ ω.2) k η‖ ^ 2 =
      ((M : ℝ) ^ N_s * (M : ℝ) ^ K) * ((N_s : ℝ) + c ^ 2 * (K : ℝ)) := by
    have hcast : ((∑ ω : (Fin N_s → Fin M) × (Fin K → Fin M),
        ‖splitPowerSum (gridPhase M ∘ ω.1) (gridPhase M ∘ ω.2) k η‖ ^ 2 : ℝ) : ℂ) =
        ((((M : ℝ) ^ N_s * (M : ℝ) ^ K) * ((N_s : ℝ) + c ^ 2 * (K : ℝ)) : ℝ) : ℂ) := by
      push_cast; exact hsum_C
    exact_mod_cast hcast
  have hcard : (Fintype.card ((Fin N_s → Fin M) × (Fin K → Fin M)) : ℝ) =
      (M : ℝ) ^ N_s * (M : ℝ) ^ K := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hcard_ne : (M : ℝ) ^ N_s * (M : ℝ) ^ K ≠ 0 := by positivity
  rw [hcard, hsum_R, inv_mul_cancel_left₀ hcard_ne]
  unfold splitEnsembleFormFactor
  dsimp [c, N]
  have hc2 : (2 * Real.cos (Real.pi * ((k : ℝ) / (N_s + 2 * K : ℕ)) * η)) ^ 2 * (K : ℝ) =
      4 * (K : ℝ) * Real.cos (Real.pi * ((k : ℝ) / (N_s + 2 * K : ℕ)) * η) ^ 2 := by ring
  rw [hc2]

/-- Concrete non-vacuity witness for `NearDoubleEnsemble`:
exact finite-ensemble form-factor identity on `Fin 3` (`M = 3, N_s = 1, K = 1, k = 1, η = 1/5`). -/
example :
    let Ω := (Fin 1 → Fin 3) × (Fin 1 → Fin 3)
    (((Fintype.card Ω : ℝ)⁻¹ *
      ∑ ω : Ω, ‖splitPowerSum (gridPhase 3 ∘ ω.1) (gridPhase 3 ∘ ω.2) 1 (1 / 5)‖ ^ 2) /
        ((1 + 2 * 1 : ℕ) : ℝ)) =
      splitEnsembleFormFactor 1 1 1 (1 / 5) :=
  ensemble_avg_normSq_splitPowerSum (N_s := 1) (K := 1) (M := 3) (k := 1) (η := 1 / 5)
    (by norm_num) (by norm_num) (by decide)

end MultiscaleBulk.Obstructions
