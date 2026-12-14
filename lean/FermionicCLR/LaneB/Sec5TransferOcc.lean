-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FermionicCLR.Core.CertAndBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace FermionicCLR

private theorem choose_two_cast (n : ℕ) (hn : 2 ≤ n) :
    (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hnat : Nat.choose n 2 * 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
  have hR : (Nat.choose n 2 : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    have := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
    exact this
  linarith

private theorem regime2_t_bound (t : ℝ) (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 39 / 40) :
    (169 : ℝ) / 20 * (1 + t) ≤ 1000 * t ^ 2 * (1 - t) := by
  by_cases h1 : t ≤ 1 / 2
  · nlinarith [sq_nonneg t]
  · by_cases h2 : t ≤ 3 / 4
    · have ht2_ge : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
      nlinarith
    · by_cases h3 : t ≤ 7 / 8
      · have ht2_ge : (9 / 16 : ℝ) ≤ t ^ 2 := by nlinarith
        nlinarith
      · have ht2_ge : (49 / 64 : ℝ) ≤ t ^ 2 := by nlinarith
        nlinarith

/-- **C07 (Sections 5.1–5.2 — Two-Copy `su(2)` Transfer Moments, Regime I Positivity,
and Occupation Restriction When Eq. (5.2) Fails):**
1. Transfer Cauchy–Schwarz: `(4 τ₂)² ≤ Δ(36 τ₃ + 16 τ₂) → τ₃ ≥ (4/9) τ₂(τ₂/Δ - 1)`.
2. Regime I (`D₂ ≥ (N/4 + 1/10) Δ`): parabola `f(x) = C(N-1,2) - (N-2)x + (4/9)x(x-1)`
   obeys `f(3N/4 - 1) = -1/9`, `f(x) ≥ (N-2)/30 - 1/9 > 0` for `x ≤ 3N/4 - 11/10`,
   giving `D₃ ≥ ((N-2)/30 - 1/9) Δ > 0` for all `N ≥ 6`.
3. Quadratic cumulant bound Eq. (T3): `L ≤ Δ(2 + (1 + 2√2)√L) → L ≤ 16 Δ² + 4 Δ`.
4. Variance quadratic: `2v + v²/P₁² ≤ P₁ Δ → P₁ Δ - 2v ≥ (√(N P₁) - P₁)²`.
5. Polynomial occupation bound: `1 - 2x² + x³ ≤ (5/4)(1 - x)` on `[0, 1]`.
6. Complete Regime II occupation restriction for `N ≥ 1000`: failure of Eq. (T2) forces
   `P₁ < 16` and `J / N > N + P₁ - 12/5`. -/
theorem c07_k3_transfer_and_occupation_restriction :
    (∀ Δ τ2 τ3 : ℝ, 0 < Δ → (4 * τ2) ^ 2 ≤ Δ * (36 * τ3 + 16 * τ2) →
      τ3 ≥ (4 / 9 : ℝ) * τ2 * (τ2 / Δ - 1)) ∧
    (∀ (N : ℕ) (Δ D2 D3 τ2 τ3 : ℝ),
      6 ≤ N → 0 < Δ → 0 ≤ τ2 →
      τ2 = ((N : ℝ) - 1) * Δ - D2 →
      D3 = (Nat.choose (N - 1) 2 : ℝ) * Δ - ((N : ℝ) - 2) * τ2 + τ3 →
      τ3 ≥ (4 / 9 : ℝ) * τ2 * (τ2 / Δ - 1) →
      D2 ≥ ((N : ℝ) / 4 + 1 / 10) * Δ →
      D3 ≥ (((N : ℝ) - 2) / 30 - 1 / 9) * Δ ∧ 0 < D3) ∧
    (∀ Δ L : ℝ, 0 < Δ → 0 ≤ L → L ≤ Δ * (2 + (1 + 2 * Real.sqrt 2) * Real.sqrt L) →
      Real.sqrt L ≤ 4 * Δ + 1 / 2 ∧ L ≤ 16 * Δ ^ 2 + 4 * Δ) ∧
    (∀ (N : ℕ) (P1 Δ v : ℝ),
      0 < P1 → 0 ≤ Δ → Δ = (N : ℝ) - P1 → 0 ≤ v →
      2 * v + v ^ 2 / P1 ^ 2 ≤ P1 * Δ →
      P1 * Δ - 2 * v ≥ (Real.sqrt ((N : ℝ) * P1) - P1) ^ 2) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 - 2 * x ^ 2 + x ^ 3 ≤ (5 / 4 : ℝ) * (1 - x)) ∧
    (∀ (N : ℕ) (Δ P1 P2 D2 L v s3 s4 : ℝ),
      1000 ≤ N → 0 < Δ → 0 < P1 → P1 = (N : ℝ) - Δ →
      D2 = (Nat.choose N 2 : ℝ) - P2 →
      0 ≤ L → L ≤ ((N : ℝ) + 14) * Δ → L ≤ 16 * Δ ^ 2 + 4 * Δ →
      0 ≤ v → P1 * Δ - 2 * v ≥ (Real.sqrt ((N : ℝ) * P1) - P1) ^ 2 →
      (N : ℝ) - 2 * s3 + s4 ≤ (5 / 4 : ℝ) * Δ →
      4 * D2 = 2 * (N : ℝ) * Δ - 2 * ((N : ℝ) - 2 * s3 + s4) - L + 2 * (P1 * Δ - 2 * v) →
      D2 < ((N : ℝ) / 4 + 1 / 10) * Δ →
      P1 < 16 ∧ (4 * P2) / (N : ℝ) > (N : ℝ) + P1 - 12 / 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Δ τ2 τ3 hΔ hcs
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
    have h1 : 36 * τ3 * Δ ≥ 16 * τ2 ^ 2 - 16 * τ2 * Δ := by nlinarith
    have h2 : (4 / 9 : ℝ) * τ2 * (τ2 / Δ - 1) * Δ = (4 / 9 : ℝ) * (τ2 ^ 2 - τ2 * Δ) := by
      field_simp [hΔ_ne]
    nlinarith
  · intro N Δ D2 D3 τ2 τ3 hN6 hΔ _hτ2 hτ2_eq hD3_eq hτ3_ge hD2_ge
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
    have hN6R : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN6
    have hch : (Nat.choose (N - 1) 2 : ℝ) = ((N : ℝ) - 1) * ((N : ℝ) - 2) / 2 := by
      rw [choose_two_cast (N - 1) (by omega), Nat.cast_sub (by omega : 1 ≤ N)]
      push_cast; ring
    set x : ℝ := τ2 / Δ
    have hτ2_x : τ2 = x * Δ := by simp only [x]; field_simp [hΔ_ne]
    have hx_le : x ≤ 3 * (N : ℝ) / 4 - 11 / 10 := by
      have : x * Δ ≤ (3 * (N : ℝ) / 4 - 11 / 10) * Δ := by linarith
      nlinarith
    have hparab :
        ((N : ℝ) - 1) * ((N : ℝ) - 2) / 2 - ((N : ℝ) - 2) * x + (4 / 9 : ℝ) * x * (x - 1) =
        (4 / 9 : ℝ) * (x - (3 * (N : ℝ) / 4 - 1)) ^ 2 -
          (((N : ℝ) - 2) / 3) * (x - (3 * (N : ℝ) / 4 - 1)) - 1 / 9 := by
      ring
    have hfx_ge :
        ((N : ℝ) - 1) * ((N : ℝ) - 2) / 2 - ((N : ℝ) - 2) * x + (4 / 9 : ℝ) * x * (x - 1) ≥
          ((N : ℝ) - 2) / 30 - 1 / 9 := by
      rw [hparab]
      have hsq : 0 ≤ (4 / 9 : ℝ) * (x - (3 * (N : ℝ) / 4 - 1)) ^ 2 := by positivity
      nlinarith
    have hD3_ge : D3 ≥ (((N : ℝ) - 2) / 30 - 1 / 9) * Δ := by
      rw [hD3_eq, hch]
      have hsub : τ3 ≥ (4 / 9 : ℝ) * x * (x - 1) * Δ := by
        rw [hτ2_x] at hτ3_ge
        linarith
      nlinarith
    have hcoef_pos : 0 < ((N : ℝ) - 2) / 30 - 1 / 9 := by linarith
    exact ⟨hD3_ge, by nlinarith⟩
  · intro Δ L hΔ hL hquad
    have hrt2_lt : Real.sqrt 2 < 3 / 2 := by
      have h1 : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    set s : ℝ := Real.sqrt L
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg L
    have hs2 : s ^ 2 = L := Real.sq_sqrt hL
    have hs_quad : s ^ 2 ≤ Δ * (2 + 4 * s) := by
      rw [hs2]
      have hstep : (1 + 2 * Real.sqrt 2) * s ≤ 4 * s :=
        mul_le_mul_of_nonneg_right (by linarith only [hrt2_lt]) hs_nn
      nlinarith only [hquad, hstep, hΔ]
    have hs_le : s ≤ 4 * Δ + 1 / 2 := by
      have hsq : (s - 2 * Δ) ^ 2 ≤ (2 * Δ + 1 / 2) ^ 2 := by nlinarith
      nlinarith
    refine ⟨hs_le, ?_⟩
    rw [← hs2]
    nlinarith
  · intro N P1 Δ v hP1 hΔ hΔ_eq hv hvar
    have hP1_ne : P1 ≠ 0 := ne_of_gt hP1
    have hNP1_nn : 0 ≤ (N : ℝ) * P1 := by nlinarith
    have hsq : (v / P1 + P1) ^ 2 ≤ (N : ℝ) * P1 := by
      have h1 : (v / P1 + P1) ^ 2 = P1 ^ 2 + (2 * v + v ^ 2 / P1 ^ 2) := by
        field_simp [hP1_ne]; ring
      rw [h1]
      nlinarith
    have hle_sqrt : v / P1 + P1 ≤ Real.sqrt ((N : ℝ) * P1) := by
      have h2 : (v / P1 + P1) ^ 2 ≤ Real.sqrt ((N : ℝ) * P1) ^ 2 := by
        rwa [Real.sq_sqrt hNP1_nn]
      have hnn : 0 ≤ Real.sqrt ((N : ℝ) * P1) := Real.sqrt_nonneg _
      nlinarith [div_nonneg hv (le_of_lt hP1)]
    have hv_le : v ≤ P1 * (Real.sqrt ((N : ℝ) * P1) - P1) := by
      have h3 : (v / P1) * P1 ≤ (Real.sqrt ((N : ℝ) * P1) - P1) * P1 :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hP1)
      rw [div_mul_cancel₀ _ hP1_ne] at h3
      linarith
    have hsq_rt : Real.sqrt ((N : ℝ) * P1) ^ 2 = (N : ℝ) * P1 := Real.sq_sqrt hNP1_nn
    nlinarith
  · intro x hx0 hx1
    have hdiff : (5 / 4 : ℝ) * (1 - x) - (1 - 2 * x ^ 2 + x ^ 3) = (1 - x) * (x - 1 / 2) ^ 2 := by
      ring
    have hnn : 0 ≤ (1 - x) * (x - 1 / 2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · intro N Δ P1 P2 D2 L v s3 s4 hN1000 hΔ hP1 hP1_eq hD2_eq hL0 hL_cum hL_quad
      _hv hG hs34 hT4 hD2_lt
    have hN1000R : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hP1_lt : P1 < 16 := by
      by_contra hP1_ge
      push Not at hP1_ge
      by_cases hΔ_small : Δ ≤ (N : ℝ) / 20
      · have hG_nn : 0 ≤ P1 * Δ - 2 * v := le_trans (sq_nonneg _) hG
        have h4D2 : 4 * D2 ≥ (2 * (N : ℝ) - 13 / 2 - 16 * Δ) * Δ := by nlinarith
        nlinarith
      · push Not at hΔ_small
        have hP1_hi : P1 < 19 * (N : ℝ) / 20 := by linarith
        have h4D2 : 4 * D2 ≥ ((N : ℝ) - 33 / 2) * Δ + 2 * (Real.sqrt ((N : ℝ) * P1) - P1) ^ 2 := by
          nlinarith
        have hneed : (169 : ℝ) / 20 * Δ ≤ (Real.sqrt ((N : ℝ) * P1) - P1) ^ 2 := by
          set t : ℝ := Real.sqrt P1 / Real.sqrt (N : ℝ)
          have hrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
          have hrtN_ne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hrtN_pos
          have hrtP_pos : 0 < Real.sqrt P1 := Real.sqrt_pos.mpr hP1
          have ht_pos : 0 < t := div_pos hrtP_pos hrtN_pos
          have ht2 : t ^ 2 = P1 / (N : ℝ) := by
            simp only [t, div_pow, Real.sq_sqrt (le_of_lt hP1), Real.sq_sqrt (le_of_lt hN_pos)]
          have hP1_t : P1 = (N : ℝ) * t ^ 2 := by rw [ht2]; field_simp [hN_ne]
          have hΔ_t : Δ = (N : ℝ) * (1 - t ^ 2) := by linarith
          have hrtNP : Real.sqrt ((N : ℝ) * P1) = (N : ℝ) * t := by
            rw [Real.sqrt_mul (le_of_lt hN_pos)]
            simp only [t]
            field_simp [hrtN_ne]
            exact Real.sq_sqrt (le_of_lt hN_pos)
          have hG_t : (Real.sqrt ((N : ℝ) * P1) - P1) ^ 2 = (N : ℝ) ^ 2 * t ^ 2 * (1 - t) ^ 2 := by
            rw [hrtNP, hP1_t]; ring
          have ht_lt1 : t < 1 := by
            have h1 : t ^ 2 < 1 := by rw [ht2, div_lt_one hN_pos]; linarith only [hP1_hi, hN_pos]
            nlinarith only [h1, ht_pos]
          have h1mt : 0 < 1 - t := by linarith only [ht_lt1]
          by_cases hP1_mid : P1 ≤ (N : ℝ) / 16
          · have ht_le : t ≤ 1 / 4 := by
              have h1 : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
                rw [ht2, div_le_iff₀ hN_pos]; linarith only [hP1_mid]
              nlinarith only [h1, ht_pos]
            rw [hG_t, hΔ_t]
            have hfac : (1 - t ^ 2) = (1 - t) * (1 + t) := by ring
            rw [hfac]
            have hstep : (169 : ℝ) / 20 * (1 + t) ≤ P1 * (1 - t) := by
              nlinarith only [hP1_ge, ht_le, ht_pos]
            have hstep2 : (169 : ℝ) / 20 * ((N : ℝ) * ((1 - t) * (1 + t))) ≤
                (N : ℝ) * (P1 * (1 - t) ^ 2) := by
              have hmul := mul_le_mul_of_nonneg_left hstep (mul_nonneg (le_of_lt hN_pos) (le_of_lt h1mt))
              linarith only [hmul]
            rw [hP1_t] at hstep2
            linarith only [hstep2]
          · push Not at hP1_mid
            have ht_ge : 1 / 4 ≤ t := by
              have h1 : (1 / 4 : ℝ) ^ 2 ≤ t ^ 2 := by
                rw [ht2, le_div_iff₀ hN_pos]; linarith only [hP1_mid]
              nlinarith only [h1, ht_pos]
            have ht_le : t ≤ 39 / 40 := by
              have h1 : t ^ 2 ≤ (39 / 40 : ℝ) ^ 2 := by
                rw [ht2, div_le_iff₀ hN_pos]; linarith only [hP1_hi, hN_pos]
              nlinarith only [h1, ht_pos]
            have hpoly := regime2_t_bound t ht_ge ht_le
            have hpolyN : (169 : ℝ) / 20 * (1 + t) ≤ (N : ℝ) * t ^ 2 * (1 - t) := by
              have hnn : 0 ≤ t ^ 2 * (1 - t) := by positivity
              nlinarith only [hpoly, hN1000R, hnn]
            rw [hG_t, hΔ_t]
            have hfac : (1 - t ^ 2) = (1 - t) * (1 + t) := by ring
            rw [hfac]
            have hmul := mul_le_mul_of_nonneg_left hpolyN (mul_nonneg (le_of_lt hN_pos) (le_of_lt h1mt))
            linarith only [hmul]
        nlinarith only [h4D2, hneed, hD2_lt, hΔ]
    refine ⟨hP1_lt, ?_⟩
    have hch : (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
      choose_two_cast N (by omega)
    have h4P2 : 4 * P2 > (N : ℝ) * ((N : ℝ) + P1 - 12 / 5) := by
      have h1 : 4 * P2 = 2 * (N : ℝ) * ((N : ℝ) - 1) - 4 * D2 := by rw [hD2_eq, hch]; ring
      nlinarith
    rw [gt_iff_lt, lt_div_iff₀ hN_pos]
    linarith

end FermionicCLR
