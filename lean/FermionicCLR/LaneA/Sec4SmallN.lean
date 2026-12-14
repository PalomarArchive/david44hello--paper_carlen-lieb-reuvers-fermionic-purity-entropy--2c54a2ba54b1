-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FermionicCLR.Core.CertAndBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-`N` Exterior Bootstrap, Gaussian Middle Cuts, and Uniform `c₂` Minimum (`c06`)

Proves `FermionicCLR.c06_small_n_bootstrap_and_middle_cuts` (Sections 4.7–4.8, Theorem 1.1
for `N = 3, 4, 5`, Theorem 1.3(1) middle cuts for `N = 6, 7`, and Remark 1.6)
unconditionally from Mathlib.
-/

@[expose] public section

open scoped BigOperators

namespace FermionicCLR

private theorem cN_eq_large' {N : ℕ} (hN : 8 ≤ N) :
    cN N = ((17 : ℝ) * (N : ℝ) ^ 2 - 135 * (N : ℝ) + 51) / (84 * (N : ℝ) - 102) := by
  unfold cN
  match N, hN with
  | n + 8, _ => rfl

private theorem cN_eq_3 : cN 3 = 1 := rfl
private theorem cN_eq_4 : cN 4 = 3 / 2 - 13 * Real.sqrt 6 / 24 := rfl
private theorem cN_eq_5 : cN 5 = 6 / 13 := rfl
private theorem cN_eq_6 : cN 6 = (583561061 : ℝ) / 193730715648 := rfl

private theorem c4_gt_one_sixth : cN 4 > 1 / 6 := by
  rw [cN_eq_4]
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hlt : 13 * Real.sqrt 6 < 32 := by
    have hnn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    nlinarith
  linarith

theorem c06_small_n_bootstrap_and_middle_cuts :
    (∀ P1 P2 : ℝ, P2 = P1 → ((Nat.choose 3 2 : ℝ) - P2) = cN 3 * (3 - P1)) ∧
    (∀ (d : ℕ) (y : Fin d → ℝ),
      (∀ i, 0 ≤ y i ∧ y i ≤ 1) →
      let p2 := ∑ i, y i ^ 2
      let p3 := ∑ i, y i ^ 3
      let p4 := ∑ i, y i ^ 4
      p2 - (4 / 9 : ℝ) * p2 ^ 2 + (2 / 3 : ℝ) * p3 - (2 / 9 : ℝ) * p4 ≤
        (13 * p2 - 4 * p2 ^ 2) / 9 ∧
      (13 * p2 - 4 * p2 ^ 2) / 9 ≤ 169 / 144) ∧
    (∀ Λ4 : ℝ, 6 ≤ Λ4 → Λ4 ≤ max 6 (13 * Real.sqrt Λ4 / 6) → Λ4 = 6) ∧
    (∀ Δ D2 : ℝ, 0 ≤ Δ → 8 * (2 * Δ - D2) ≤ 4 * (1 + 13 * Real.sqrt 6 / 12) * Δ →
      D2 ≥ cN 4 * Δ ∧ cN 4 > 1 / 6) ∧
    (∀ P1 P2 : ℝ,
      18 * P2 ≤ (6 - 4 * ((1 : ℝ) / 6)) * (25 + P1) + ((1 : ℝ) / 6) * (16 * P1 + 4 * P2) →
      ((Nat.choose 5 2 : ℝ) - P2) ≥ cN 5 * (5 - P1)) ∧
    (∀ P1 P2 P3 : ℝ,
      let Δ := 6 - P1
      let D2 := (Nat.choose 6 2 : ℝ) - P2
      let D3 := (Nat.choose 6 3 : ℝ) - P3
      let W6 := 2 * Δ - 2 * D2 + D3
      16 * P2 + 9 * P3 ≤ (10 - (30 : ℝ) / 13) * (36 + P1) + ((6 : ℝ) / 13) * (25 * P1 + 4 * P2) →
      0 ≤ W6 →
      184 * D2 + 117 * D3 ≥ 250 * Δ ∧
      209 * D3 ≥ 66 * Δ + 92 * W6 ∧
      D3 ≥ (66 : ℝ) / 209 * Δ) ∧
    (∀ P1 P3 : ℝ,
      32 * P3 ≤ 20 * (49 + P1) →
      ((Nat.choose 7 3 : ℝ) - P3) ≥ (5 / 8 : ℝ) * (7 - P1)) ∧
    (∀ N : ℕ, 3 ≤ N →
      0 < cN N ∧ cN 6 / 5 ≤ cN N / ((N : ℝ) - 1)) ∧
    (cN 6 / 5 > (6 : ℝ) / 10000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P1 P2 hP
    have hc : (Nat.choose 3 2 : ℝ) = 3 := by exact_mod_cast (by decide : Nat.choose 3 2 = 3)
    rw [hc, hP, cN_eq_3]; ring
  · intro d y hy
    dsimp only
    have hpt : ∀ i : Fin d, (2 / 3 : ℝ) * y i ^ 3 - (2 / 9 : ℝ) * y i ^ 4 ≤ (4 / 9 : ℝ) * y i ^ 2 := by
      intro i
      have h1 : 3 * y i - y i ^ 2 ≤ 2 := by nlinarith [sq_nonneg (y i - 1), (hy i).1, (hy i).2]
      nlinarith [sq_nonneg (y i)]
    have hsum : (2 / 3 : ℝ) * (∑ i, y i ^ 3) - (2 / 9 : ℝ) * (∑ i, y i ^ 4) ≤
        (4 / 9 : ℝ) * (∑ i, y i ^ 2) := by
      have hrew : (2 / 3 : ℝ) * (∑ i, y i ^ 3) - (2 / 9 : ℝ) * (∑ i, y i ^ 4) =
          ∑ i, ((2 / 3 : ℝ) * y i ^ 3 - (2 / 9 : ℝ) * y i ^ 4) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hrew, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hpt i
    constructor
    · linarith
    · nlinarith [sq_nonneg (2 * (∑ i, y i ^ 2) - 13 / 4)]
  · intro Λ4 h6 hmax
    by_contra hne
    have hgt : 6 < Λ4 := lt_of_le_of_ne h6 (Ne.symm hne)
    have hle : Λ4 ≤ 13 * Real.sqrt Λ4 / 6 := by
      rcases le_total 6 (13 * Real.sqrt Λ4 / 6) with h | h
      · rwa [max_eq_right h] at hmax
      · rw [max_eq_left h] at hmax; linarith
    have hsq : Real.sqrt Λ4 ^ 2 = Λ4 := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg Λ4]
  · intro Δ D2 _ h
    refine ⟨?_, c4_gt_one_sixth⟩
    rw [cN_eq_4]
    linarith
  · intro P1 P2 h
    have hc : (Nat.choose 5 2 : ℝ) = 10 := by exact_mod_cast (by decide : Nat.choose 5 2 = 10)
    rw [hc, cN_eq_5]; linarith
  · intro P1 P2 P3
    dsimp only
    intro h hW6
    have hc2 : (Nat.choose 6 2 : ℝ) = 15 := by exact_mod_cast (by decide : Nat.choose 6 2 = 15)
    have hc3 : (Nat.choose 6 3 : ℝ) = 20 := by exact_mod_cast (by decide : Nat.choose 6 3 = 20)
    rw [hc2, hc3] at hW6 ⊢
    refine ⟨by linarith, by linarith, by linarith⟩
  · intro P1 P3 h
    have hc : (Nat.choose 7 3 : ℝ) = 35 := by exact_mod_cast (by decide : Nat.choose 7 3 = 35)
    rw [hc]; linarith
  · intro N hN
    rcases (show N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ 8 ≤ N by omega) with
      rfl | rfl | rfl | rfl | rfl | h8
    · unfold cN; norm_num
    · have hc4 := c4_gt_one_sixth
      refine ⟨by linarith, ?_⟩
      have hc6 : cN 6 / 5 < 1 / 18 := by unfold cN; norm_num
      have hdiv : cN 4 / ((4 : ℝ) - 1) > 1 / 18 := by linarith
      push_cast; linarith
    · unfold cN; norm_num
    · unfold cN; norm_num
    · unfold cN; norm_num
    · have hNr : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h8
      rw [cN_eq_large' h8]
      have hd : (0 : ℝ) < 84 * (N : ℝ) - 102 := by linarith
      have hnum : (0 : ℝ) < 17 * (N : ℝ) ^ 2 - 135 * (N : ℝ) + 51 := by nlinarith
      constructor
      · exact div_pos hnum hd
      · have hc6 : cN 6 / 5 < (1 : ℝ) / 100 := by rw [cN_eq_6]; norm_num
        have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
        have hlow : (1 : ℝ) / 100 ≤
            ((17 : ℝ) * (N : ℝ) ^ 2 - 135 * (N : ℝ) + 51) / (84 * (N : ℝ) - 102) /
              ((N : ℝ) - 1) := by
          rw [div_div, le_div_iff₀ (by positivity)]
          nlinarith
        linarith
  · unfold cN; norm_num

end FermionicCLR
