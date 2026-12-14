-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FermionicCLR.Core.Interfaces
import FermionicCLR.LaneB.Sec5TransferOcc
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace FermionicCLR

private theorem choose_three_cast (N : ℕ) (hN : 3 ≤ N) :
    (Nat.choose N 3 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6 := by
  have h1 : Nat.choose N 3 * 6 = N * (N - 1) * (N - 2) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose N 3
    have h3 : Nat.factorial 3 = 6 := by decide
    have hd : Nat.descFactorial N 3 = N * (N - 1) * (N - 2) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
    rw [h3, hd] at hdesc
    linarith
  have h1R : (Nat.choose N 3 : ℝ) * 6 = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
    have := congrArg (Nat.cast (R := ℝ)) h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N)] at this
    exact this
  linarith

/-- **C08 (Sections 5.3–5.4 — Uncentered Cubic Estimate, Near-Maximal Pair Eigenvalue,
and Schatten-4 Closure of `k = 3` for All `N ≥ 1000`):**
1. Spectral identity `z + (N/2)(1 - z/N)² = N/2 + z²/(2N) ≤ N/2 + h²/(2N)` for `0 ≤ z ≤ h`.
2. Uncentered cubic absorption: `κ = N/4`, `R_H ≤ 25 N² P₁`, `2 Tr(A Z_H) ≤ 10 N P₁`,
   and Eq. (T5) yield `J² / N ≤ (N/2 + h²/(2N)) J + 610 N P₁`.
3. Near-maximal pair eigenvalue: for `N ≥ 1000`, `0 < P₁ < 16`, `0 < h ≤ N`, and
   `J / N > N + P₁ - 12/5`, the bound forces `P₁ < 7` and `N - h < 5`.
4. Schatten-4 bound: `P₁ < 7`, `N - h < 5`, `N ≥ 1000`, `√P₁(ζ) ≤ (N-1)/h · √P₁`, and
   Eq. (T6) force `√P₁ < 3`, `√P₁(ζ) < 3`, sum of 4 squared `S₄` norms `< 18 N`,
   `6 √P₃ < 72 N`, and `P₃ < 144 N² < C(N, 3)`.
5. Complete two-regime lower bound on `ThreeBodyTransferSystem`:
   `D₃ ≥ min(((N-2)/30 - 1/9) Δ, C(N, 3) - 144 N²) > 0`. -/
theorem c08_k3_uncentered_and_schatten4_closure :
    (∀ N : ℕ, 0 < N → ∀ z h : ℝ, 0 ≤ z → z ≤ h →
      z + ((N : ℝ) / 2) * (1 - z / (N : ℝ)) ^ 2 = (N : ℝ) / 2 + z ^ 2 / (2 * (N : ℝ)) ∧
      (N : ℝ) / 2 + z ^ 2 / (2 * (N : ℝ)) ≤ (N : ℝ) / 2 + h ^ 2 / (2 * (N : ℝ))) ∧
    (∀ (N : ℕ) (P1 h J RH TpH J0 trH3 trAZH trKH3 : ℝ),
      0 < N → 0 ≤ RH → 0 ≤ TpH → 0 ≤ J0 →
      J ^ 2 / (N : ℝ) ≤ trH3 + 2 * trAZH + 4 * trKH3 →
      trKH3 ≤ TpH →
      RH ≤ 25 * (N : ℝ) ^ 2 * P1 →
      2 * trAZH ≤ 10 * (N : ℝ) * P1 →
      TpH ≤ Real.sqrt (J0 * (((N : ℝ) / 4) * TpH + RH) / 2) + RH / (N : ℝ) →
      trH3 + ((N : ℝ) / 2) * J0 ≤ ((N : ℝ) / 2 + h ^ 2 / (2 * (N : ℝ))) * J →
      J ^ 2 / (N : ℝ) ≤ ((N : ℝ) / 2 + h ^ 2 / (2 * (N : ℝ))) * J + 610 * (N : ℝ) * P1) ∧
    (∀ (N : ℕ) (P1 h J : ℝ),
      1000 ≤ N → 0 ≤ P1 → P1 < 16 → 0 < h → h ≤ (N : ℝ) →
      J > (N : ℝ) * ((N : ℝ) + P1 - 12 / 5) →
      J ^ 2 / (N : ℝ) ≤ ((N : ℝ) / 2 + h ^ 2 / (2 * (N : ℝ))) * J + 610 * (N : ℝ) * P1 →
      P1 < 7 ∧ (N : ℝ) - h < 5) ∧
    (∀ (N : ℕ) (P1 h P1zeta P3 : ℝ),
      1000 ≤ N → 0 ≤ P1 → P1 < 7 → 0 < h → h ≤ (N : ℝ) → (N : ℝ) - h < 5 →
      0 ≤ P1zeta → 0 ≤ P3 →
      Real.sqrt P1zeta ≤ ((N : ℝ) - 1) / h * Real.sqrt P1 →
      6 * Real.sqrt P3 ≤
        4 * (Real.sqrt 2 * (N : ℝ) * ((N : ℝ) - h + Real.sqrt P1) + 2 * h * Real.sqrt P1zeta) →
      Real.sqrt P1 < 3 ∧
      Real.sqrt P1zeta < 3 ∧
      Real.sqrt 2 * (N : ℝ) * ((N : ℝ) - h + Real.sqrt P1) + 2 * h * Real.sqrt P1zeta < 18 * (N : ℝ) ∧
      6 * Real.sqrt P3 < 72 * (N : ℝ) ∧
      P3 < 144 * (N : ℝ) ^ 2 ∧
      144 * (N : ℝ) ^ 2 < (Nat.choose N 3 : ℝ)) ∧
    (∀ S : ThreeBodyTransferSystem,
      S.D3 ≥ min ((((S.N : ℝ) - 2) / 30 - 1 / 9) * S.Δ)
                 ((Nat.choose S.N 3 : ℝ) - 144 * (S.N : ℝ) ^ 2) ∧
      0 < S.D3) := by
  have h1 : ∀ N : ℕ, 0 < N → ∀ z h : ℝ, 0 ≤ z → z ≤ h →
      z + ((N : ℝ) / 2) * (1 - z / (N : ℝ)) ^ 2 = (N : ℝ) / 2 + z ^ 2 / (2 * (N : ℝ)) ∧
      (N : ℝ) / 2 + z ^ 2 / (2 * (N : ℝ)) ≤ (N : ℝ) / 2 + h ^ 2 / (2 * (N : ℝ)) := by
    intro N hN z h hz hzh
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    refine ⟨by field_simp [hN_ne]; ring, ?_⟩
    have hsq : z ^ 2 ≤ h ^ 2 := by nlinarith
    have hdiv : z ^ 2 / (2 * (N : ℝ)) ≤ h ^ 2 / (2 * (N : ℝ)) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    linarith
  have h2 : ∀ (N : ℕ) (P1 h J RH TpH J0 trH3 trAZH trKH3 : ℝ),
      0 < N → 0 ≤ RH → 0 ≤ TpH → 0 ≤ J0 →
      J ^ 2 / (N : ℝ) ≤ trH3 + 2 * trAZH + 4 * trKH3 →
      trKH3 ≤ TpH →
      RH ≤ 25 * (N : ℝ) ^ 2 * P1 →
      2 * trAZH ≤ 10 * (N : ℝ) * P1 →
      TpH ≤ Real.sqrt (J0 * (((N : ℝ) / 4) * TpH + RH) / 2) + RH / (N : ℝ) →
      trH3 + ((N : ℝ) / 2) * J0 ≤ ((N : ℝ) / 2 + h ^ 2 / (2 * (N : ℝ))) * J →
      J ^ 2 / (N : ℝ) ≤ ((N : ℝ) / 2 + h ^ 2 / (2 * (N : ℝ))) * J + 610 * (N : ℝ) * P1 := by
    intro N P1 h J RH TpH J0 trH3 trAZH trKH3 hN hRH hTpH hJ0 hT5 htrKH3 hRH_le htrAZH hTpH_le htrH3
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hamgm : Real.sqrt (J0 * (((N : ℝ) / 4) * TpH + RH) / 2) ≤
        ((N : ℝ) / 16) * J0 + TpH / 2 + 2 * RH / (N : ℝ) := by
      have hrhs_nn : 0 ≤ ((N : ℝ) / 16) * J0 + TpH / 2 + 2 * RH / (N : ℝ) := by positivity
      have hsq : J0 * (((N : ℝ) / 4) * TpH + RH) / 2 ≤
          (((N : ℝ) / 16) * J0 + TpH / 2 + 2 * RH / (N : ℝ)) ^ 2 := by
        have hid : (((N : ℝ) / 16) * J0 + TpH / 2 + 2 * RH / (N : ℝ)) ^ 2 -
            J0 * (((N : ℝ) / 4) * TpH + RH) / 2 =
            (((N : ℝ) / 16) * J0 - (TpH / 2 + 2 * RH / (N : ℝ))) ^ 2 := by
          field_simp [hN_ne]; ring
        nlinarith [sq_nonneg (((N : ℝ) / 16) * J0 - (TpH / 2 + 2 * RH / (N : ℝ)))]
      calc Real.sqrt (J0 * (((N : ℝ) / 4) * TpH + RH) / 2)
          ≤ Real.sqrt ((((N : ℝ) / 16) * J0 + TpH / 2 + 2 * RH / (N : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = ((N : ℝ) / 16) * J0 + TpH / 2 + 2 * RH / (N : ℝ) := Real.sqrt_sq hrhs_nn
    have h4TpH : 4 * TpH ≤ ((N : ℝ) / 2) * J0 + 24 * RH / (N : ℝ) := by
      have hsum : 8 * (2 * RH / (N : ℝ) + RH / (N : ℝ)) = 24 * RH / (N : ℝ) := by ring
      linarith
    have h24RH : 24 * RH / (N : ℝ) ≤ 600 * (N : ℝ) * P1 := by
      rw [div_le_iff₀ hN_pos]
      nlinarith
    linarith
  have h3 : ∀ (N : ℕ) (P1 h J : ℝ),
      1000 ≤ N → 0 ≤ P1 → P1 < 16 → 0 < h → h ≤ (N : ℝ) →
      J > (N : ℝ) * ((N : ℝ) + P1 - 12 / 5) →
      J ^ 2 / (N : ℝ) ≤ ((N : ℝ) / 2 + h ^ 2 / (2 * (N : ℝ))) * J + 610 * (N : ℝ) * P1 →
      P1 < 7 ∧ (N : ℝ) - h < 5 := by
    intro N P1 h J hN1000 hP1_nn _hP1_lt hh_pos hh_le hJ_gt hJ_le
    have hN1000R : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hJ_pos : 0 < J := by nlinarith
    have h610 : 610 * (N : ℝ) * P1 ≤ (62 / 100 : ℝ) * P1 * J := by
      have hJ_min : (9976 / 10 : ℝ) * (N : ℝ) ≤ J := by nlinarith
      nlinarith
    have hcomb : J ^ 2 / (N : ℝ) ≤ ((N : ℝ) / 2 + h ^ 2 / (2 * (N : ℝ)) + (62 / 100 : ℝ) * P1) * J := by
      linarith
    have hdiv : J / (N : ℝ) ≤ (N : ℝ) / 2 + h ^ 2 / (2 * (N : ℝ)) + (62 / 100 : ℝ) * P1 := by
      have h1 : (J / (N : ℝ)) * J ≤ ((N : ℝ) / 2 + h ^ 2 / (2 * (N : ℝ)) + (62 / 100 : ℝ) * P1) * J := by
        have : (J / (N : ℝ)) * J = J ^ 2 / (N : ℝ) := by ring
        rwa [this]
      nlinarith
    have hJ_div : (N : ℝ) + P1 - 12 / 5 < J / (N : ℝ) := by
      rw [lt_div_iff₀ hN_pos]; linarith
    have hkey : ((N : ℝ) ^ 2 - h ^ 2) / (2 * (N : ℝ)) + (38 / 100 : ℝ) * P1 < 12 / 5 := by
      have : (N : ℝ) - ((N : ℝ) / 2 + h ^ 2 / (2 * (N : ℝ))) = ((N : ℝ) ^ 2 - h ^ 2) / (2 * (N : ℝ)) := by
        field_simp [hN_ne]; ring
      linarith
    have hdiff_nn : 0 ≤ ((N : ℝ) ^ 2 - h ^ 2) / (2 * (N : ℝ)) :=
      div_nonneg (by nlinarith) (by positivity)
    have hP1_lt7 : P1 < 7 := by linarith
    have hN2h2 : (N : ℝ) ^ 2 - h ^ 2 < (24 / 5 : ℝ) * (N : ℝ) := by
      have : ((N : ℝ) ^ 2 - h ^ 2) / (2 * (N : ℝ)) < 12 / 5 := by linarith
      rw [div_lt_iff₀ (by positivity)] at this
      linarith
    have hNh_lt5 : (N : ℝ) - h < 5 := by
      nlinarith
    exact ⟨hP1_lt7, hNh_lt5⟩
  have h4 : ∀ (N : ℕ) (P1 h P1zeta P3 : ℝ),
      1000 ≤ N → 0 ≤ P1 → P1 < 7 → 0 < h → h ≤ (N : ℝ) → (N : ℝ) - h < 5 →
      0 ≤ P1zeta → 0 ≤ P3 →
      Real.sqrt P1zeta ≤ ((N : ℝ) - 1) / h * Real.sqrt P1 →
      6 * Real.sqrt P3 ≤
        4 * (Real.sqrt 2 * (N : ℝ) * ((N : ℝ) - h + Real.sqrt P1) + 2 * h * Real.sqrt P1zeta) →
      Real.sqrt P1 < 3 ∧
      Real.sqrt P1zeta < 3 ∧
      Real.sqrt 2 * (N : ℝ) * ((N : ℝ) - h + Real.sqrt P1) + 2 * h * Real.sqrt P1zeta < 18 * (N : ℝ) ∧
      6 * Real.sqrt P3 < 72 * (N : ℝ) ∧
      P3 < 144 * (N : ℝ) ^ 2 ∧
      144 * (N : ℝ) ^ 2 < (Nat.choose N 3 : ℝ) := by
    intro N P1 h P1zeta P3 hN1000 hP1_nn hP1_lt7 hh_pos hh_le hNh_lt5 _hP1z_nn hP3_nn hrtz_le hP3_le
    have hN1000R : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
    have hrtP1_lt265 : Real.sqrt P1 < 265 / 100 := by
      have hsq : Real.sqrt P1 ^ 2 < (265 / 100 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hP1_nn]; norm_num; linarith
      nlinarith [Real.sqrt_nonneg P1]
    have hrtP1_lt3 : Real.sqrt P1 < 3 := by linarith
    have hrt2_lt : Real.sqrt 2 < 142 / 100 := by
      have hsq : Real.sqrt 2 ^ 2 < (142 / 100 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hratio : ((N : ℝ) - 1) / h ≤ 999 / 995 := by
      rw [div_le_iff₀ hh_pos]
      nlinarith
    have hrtz_lt267 : Real.sqrt P1zeta < 267 / 100 := by
      have h1 : ((N : ℝ) - 1) / h * Real.sqrt P1 ≤ (999 / 995 : ℝ) * Real.sqrt P1 :=
        mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg P1)
      linarith
    have hrtz_lt3 : Real.sqrt P1zeta < 3 := by linarith
    have hsum_lt18 :
        Real.sqrt 2 * (N : ℝ) * ((N : ℝ) - h + Real.sqrt P1) + 2 * h * Real.sqrt P1zeta <
          18 * (N : ℝ) := by
      have ht1 : Real.sqrt 2 * (N : ℝ) * ((N : ℝ) - h + Real.sqrt P1) <
          (142 / 100 : ℝ) * (N : ℝ) * (5 + 265 / 100) := by
        have hpos1 : 0 ≤ (N : ℝ) - h + Real.sqrt P1 := by linarith [Real.sqrt_nonneg P1]
        have ha : Real.sqrt 2 * (N : ℝ) < (142 / 100 : ℝ) * (N : ℝ) := by nlinarith
        have hb : (N : ℝ) - h + Real.sqrt P1 < 5 + 265 / 100 := by linarith
        nlinarith [ha, hb, hpos1, Real.sqrt_nonneg 2]
      have ht2 : 2 * h * Real.sqrt P1zeta < 2 * (N : ℝ) * (267 / 100) := by
        nlinarith [Real.sqrt_nonneg P1zeta]
      linarith
    have h6P3_lt : 6 * Real.sqrt P3 < 72 * (N : ℝ) := by linarith
    have hP3_lt : P3 < 144 * (N : ℝ) ^ 2 := by
      have hrtP3_lt : Real.sqrt P3 < 12 * (N : ℝ) := by linarith
      have hsq : Real.sqrt P3 ^ 2 < (12 * (N : ℝ)) ^ 2 := by nlinarith [Real.sqrt_nonneg P3]
      rw [Real.sq_sqrt hP3_nn] at hsq
      linarith
    have h144_lt : 144 * (N : ℝ) ^ 2 < (Nat.choose N 3 : ℝ) := by
      rw [choose_three_cast N (by omega)]
      nlinarith
    exact ⟨hrtP1_lt3, hrtz_lt3, hsum_lt18, h6P3_lt, hP3_lt, h144_lt⟩
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro S
  have hc07 := c07_k3_transfer_and_occupation_restriction
  have hSN : 1000 ≤ S.N := S.hN
  have hN1000R : (1000 : ℝ) ≤ (S.N : ℝ) := by exact_mod_cast hSN
  have hterm1_pos : 0 < (((S.N : ℝ) - 2) / 30 - 1 / 9) * S.Δ := by
    have : 0 < ((S.N : ℝ) - 2) / 30 - 1 / 9 := by linarith
    exact mul_pos this S.hΔ
  have hterm2_pos : 0 < (Nat.choose S.N 3 : ℝ) - 144 * (S.N : ℝ) ^ 2 := by
    rw [choose_three_cast S.N (by omega)]
    nlinarith
  have hmin_pos : 0 < min ((((S.N : ℝ) - 2) / 30 - 1 / 9) * S.Δ)
      ((Nat.choose S.N 3 : ℝ) - 144 * (S.N : ℝ) ^ 2) :=
    lt_min hterm1_pos hterm2_pos
  by_cases hReg : S.D2 ≥ ((S.N : ℝ) / 4 + 1 / 10) * S.Δ
  · have hτ3_ge := hc07.1 S.Δ S.τ2 S.τ3 S.hΔ S.hτ3_cs
    have hD3_ge := (hc07.2.1 S.N S.Δ S.D2 S.D3 S.τ2 S.τ3 (by omega) S.hΔ S.hτ2_nonneg
      S.hτ2_def S.hD3_transfer hτ3_ge hReg).1
    exact ⟨le_trans (min_le_left _ _) hD3_ge, lt_of_lt_of_le hterm1_pos hD3_ge⟩
  · push Not at hReg
    have hL_quad := (hc07.2.2.1 S.Δ S.L S.hΔ S.hL_nonneg S.hL_quad).2
    have hG := hc07.2.2.2.1 S.N S.P1 S.Δ S.v S.hP1_pos (le_of_lt S.hΔ) (by linarith [S.hP1_def])
      S.hv_nonneg S.hv_var
    obtain ⟨hP1_lt16, hJ_div⟩ := hc07.2.2.2.2.2 S.N S.Δ S.P1 S.P2 S.D2 S.L S.v S.s3 S.s4
      hSN S.hΔ S.hP1_pos S.hP1_def S.hD2_def S.hL_nonneg S.hL_cumulant hL_quad S.hv_nonneg hG
      S.hs34 S.hT4 hReg
    obtain ⟨hT5, htrKH3, hRH_le, htrAZH, hTpH_le, htrH3, hrtz_le, hP3_le⟩ := S.hRegimeII hReg
    have hJ_cub := h2 S.N S.P1 S.h S.J S.RH S.TpH S.J0 S.trH3 S.trAZH S.trKH3
      (by omega) S.hRH_nonneg S.hTpH_nonneg S.hJ0_nonneg hT5 htrKH3 hRH_le htrAZH hTpH_le htrH3
    have hJ_gt : S.J > (S.N : ℝ) * ((S.N : ℝ) + S.P1 - 12 / 5) := by
      rw [S.hJ_def]
      rw [gt_iff_lt, lt_div_iff₀ (by linarith : (0 : ℝ) < (S.N : ℝ))] at hJ_div
      linarith
    obtain ⟨hP1_lt7, hNh_lt5⟩ := h3 S.N S.P1 S.h S.J S.hN (le_of_lt S.hP1_pos) hP1_lt16
      S.hh_bounds.1 S.hh_bounds.2 hJ_gt hJ_cub
    have hP3_lt := (h4 S.N S.P1 S.h S.P1zeta S.P3 S.hN (le_of_lt S.hP1_pos) hP1_lt7
      S.hh_bounds.1 S.hh_bounds.2 hNh_lt5 S.hP1zeta_nonneg S.hP3_nonneg hrtz_le hP3_le).2.2.2.2.1
    have hD3_ge : S.D3 ≥ (Nat.choose S.N 3 : ℝ) - 144 * (S.N : ℝ) ^ 2 := by
      rw [S.hD3_def]; linarith
    exact ⟨le_trans (min_le_right _ _) hD3_ge, lt_of_lt_of_le hterm2_pos hD3_ge⟩

end FermionicCLR
