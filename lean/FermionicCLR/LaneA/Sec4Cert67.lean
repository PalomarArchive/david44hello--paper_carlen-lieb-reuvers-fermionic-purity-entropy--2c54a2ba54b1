-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FermionicCLR.Core.CertAndBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Rational Certificates and Analytic Closure for `N = 6` and `N = 7` (`c05`)

Proves `FermionicCLR.c05_exact_rational_cert_n6_n7` (Section 4.6, Eq. (K13), Tables 2–3,
and Appendix A `close_two.py`) unconditionally from Mathlib.
-/

@[expose] public section

open scoped BigOperators

namespace FermionicCLR

private theorem cert_branch_sound (B : CertBranch) (Δ L D2 r q : ℝ)
    (hV : CertBranchValid B) (hΔ : 0 ≤ Δ) (_hL : 0 ≤ L) (hr : 0 ≤ r)
    (h4r : 4 * r ≤ q) (hq : q ≤ (certConstant B : ℝ) + (certSlope B : ℝ) * r)
    (hL_le : L ≤ Δ * q)
    (hD2 : 4 * D2 ≥ (certTarget B : ℝ) * Δ - L * (1 - (certPenalty B : ℝ) * r)) :
    4 * D2 ≥ (certSlack B : ℝ) * Δ := by
  rcases hV with ⟨_, _, _, _, _, _, _, _, hslope0, hslope4, hpen_r0, hmono, _⟩
  have hslope0' : (0 : ℝ) < (certSlope B : ℝ) := by exact_mod_cast hslope0
  have hslope4' : (certSlope B : ℝ) < 4 := by exact_mod_cast hslope4
  have hpen_r0' : (certPenalty B : ℝ) * (certRadius B : ℝ) < 1 := by exact_mod_cast hpen_r0
  have hmono' : (certPenalty B : ℝ) * ((certConstant B : ℝ) +
      2 * (certSlope B : ℝ) * (certRadius B : ℝ)) < (certSlope B : ℝ) := by
    exact_mod_cast hmono
  have h4ms : (0 : ℝ) < 4 - (certSlope B : ℝ) := by linarith
  have hr0_def : (certRadius B : ℝ) = (certConstant B : ℝ) / (4 - (certSlope B : ℝ)) := by
    unfold certRadius; push_cast; rfl
  have hr_le_r0 : r ≤ (certRadius B : ℝ) := by
    rw [hr0_def, le_div_iff₀ h4ms]
    linarith
  have hr0_nn : (0 : ℝ) ≤ (certRadius B : ℝ) := by linarith
  have hconst_nn : (0 : ℝ) ≤ (certConstant B : ℝ) := by
    rw [hr0_def, div_nonneg_iff] at hr0_nn
    rcases hr0_nn with ⟨hc, _⟩ | ⟨_, hd⟩
    · exact hc
    · linarith
  have hfac_pos : 0 < 1 - (certPenalty B : ℝ) * r := by
    rcases le_or_gt 0 (certPenalty B : ℝ) with hpen | hpen
    · nlinarith
    · nlinarith
  have hphi_le : ((certConstant B : ℝ) + (certSlope B : ℝ) * r) * (1 - (certPenalty B : ℝ) * r) ≤
      (certUpper B : ℝ) := by
    have hupper_eq : (certUpper B : ℝ) =
        ((certConstant B : ℝ) + (certSlope B : ℝ) * (certRadius B : ℝ)) *
          (1 - (certPenalty B : ℝ) * (certRadius B : ℝ)) := by
      unfold certUpper; push_cast; rfl
    rw [hupper_eq]
    have hdiff : ((certConstant B : ℝ) + (certSlope B : ℝ) * (certRadius B : ℝ)) *
          (1 - (certPenalty B : ℝ) * (certRadius B : ℝ)) -
        ((certConstant B : ℝ) + (certSlope B : ℝ) * r) * (1 - (certPenalty B : ℝ) * r) =
        ((certRadius B : ℝ) - r) *
          ((certSlope B : ℝ) - (certPenalty B : ℝ) *
            ((certConstant B : ℝ) + (certSlope B : ℝ) * ((certRadius B : ℝ) + r))) := by ring
    have hpos_br : 0 ≤ (certSlope B : ℝ) - (certPenalty B : ℝ) *
        ((certConstant B : ℝ) + (certSlope B : ℝ) * ((certRadius B : ℝ) + r)) := by
      rcases le_or_gt 0 (certPenalty B : ℝ) with hpen | hpen
      · have h1 : (certSlope B : ℝ) * ((certRadius B : ℝ) + r) ≤
            2 * (certSlope B : ℝ) * (certRadius B : ℝ) := by nlinarith
        have h2 : (certPenalty B : ℝ) *
            ((certConstant B : ℝ) + (certSlope B : ℝ) * ((certRadius B : ℝ) + r)) ≤
            (certPenalty B : ℝ) *
              ((certConstant B : ℝ) + 2 * (certSlope B : ℝ) * (certRadius B : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hpen
        linarith
      · have h1 : 0 ≤ (certConstant B : ℝ) + (certSlope B : ℝ) * ((certRadius B : ℝ) + r) := by
          nlinarith
        nlinarith
    have hmul : 0 ≤ ((certRadius B : ℝ) - r) *
        ((certSlope B : ℝ) - (certPenalty B : ℝ) *
          ((certConstant B : ℝ) + (certSlope B : ℝ) * ((certRadius B : ℝ) + r))) :=
      mul_nonneg (by linarith) hpos_br
    linarith
  have hLq : L * (1 - (certPenalty B : ℝ) * r) ≤ (certUpper B : ℝ) * Δ := by
    have h1 : L * (1 - (certPenalty B : ℝ) * r) ≤
        (Δ * q) * (1 - (certPenalty B : ℝ) * r) :=
      mul_le_mul_of_nonneg_right hL_le hfac_pos.le
    have h2 : (Δ * q) * (1 - (certPenalty B : ℝ) * r) ≤
        Δ * (((certConstant B : ℝ) + (certSlope B : ℝ) * r) * (1 - (certPenalty B : ℝ) * r)) := by
      have hq' : q * (1 - (certPenalty B : ℝ) * r) ≤
          ((certConstant B : ℝ) + (certSlope B : ℝ) * r) * (1 - (certPenalty B : ℝ) * r) :=
        mul_le_mul_of_nonneg_right hq hfac_pos.le
      calc
        (Δ * q) * (1 - (certPenalty B : ℝ) * r) = Δ * (q * (1 - (certPenalty B : ℝ) * r)) := by ring
        _ ≤ Δ * (((certConstant B : ℝ) + (certSlope B : ℝ) * r) * (1 - (certPenalty B : ℝ) * r)) :=
          mul_le_mul_of_nonneg_left hq' hΔ
    have h3 : Δ * (((certConstant B : ℝ) + (certSlope B : ℝ) * r) * (1 - (certPenalty B : ℝ) * r)) ≤
        Δ * (certUpper B : ℝ) := mul_le_mul_of_nonneg_left hphi_le hΔ
    linarith
  have hslack_eq : (certSlack B : ℝ) = (certTarget B : ℝ) - (certUpper B : ℝ) := by
    unfold certSlack; push_cast; rfl
  rw [hslack_eq]
  linarith

theorem c05_exact_rational_cert_n6_n7 :
    (∀ (d N : ℕ) (x : ℝ) (a b c : Fin d → ℝ),
      0 ≤ x → x ≤ 1 →
      (∀ j, 0 ≤ a j ∧ 0 ≤ c j ∧ c j ≤ b j) →
      (∑ j, a j = (N : ℝ) - 1) →
      (∑ j, b j = (N : ℝ)) →
      ∑ j, |x * (1 - x) * (a j - (b j - c j))| ≤ (2 * (N : ℝ) - 1) / 4) ∧
    (∀ x a b : ℝ, 0 ≤ x → x ≤ 1 → a ^ 2 + b ^ 2 = 1 →
      2 * ((a * Real.sqrt x + b * Real.sqrt (3 * (1 - x))) ^ 2 + 2 * x * b ^ 2) ≤
        3 + Real.sqrt (9 - 8 * x ^ 2)) ∧
    (∀ hOp xMax : ℝ, 0 ≤ xMax → xMax ≤ 1 → hOp ≤ 3 + Real.sqrt (9 - 8 * xMax ^ 2) →
      ((273 : ℝ) / 50 < hOp → xMax < (61 : ℝ) / 100) ∧
      ((279 : ℝ) / 50 < hOp → xMax < (11 : ℝ) / 20)) ∧
    (∀ (B : CertBranch) (Δ L D2 r q : ℝ),
      CertBranchValid B →
      0 ≤ Δ → 0 ≤ L → 0 ≤ r →
      4 * r ≤ q →
      q ≤ (certConstant B : ℝ) + (certSlope B : ℝ) * r →
      L ≤ Δ * q →
      4 * D2 ≥ (certTarget B : ℝ) * Δ - L * (1 - (certPenalty B : ℝ) * r) →
      4 * D2 ≥ (certSlack B : ℝ) * Δ) ∧
    (CertBranchValid certBranch1 ∧
      certConstant certBranch1 = 258 / 29 ∧
      certSlope certBranch1 = 193980 / 255983 ∧
      certRadius certBranch1 = 1138683 / 414976 ∧
      certSlack certBranch1 = 583561061 / 48432678912) ∧
    (CertBranchValid certBranch2 ∧
      certConstant certBranch2 = 2284809 / 290000 ∧
      certSlope certBranch2 = 2992 / 2697 ∧
      certRadius certBranch2 = 212487237 / 77960000 ∧
      certSlack certBranch2 = 1542262269892109 / 26088487779920000) ∧
    (CertBranchValid certBranch3 ∧
      certConstant certBranch3 = 89889 / 11600 ∧
      certSlope certBranch3 = 496 / 435 ∧
      certRadius certBranch3 = 269667 / 99520 ∧
      certSlack certBranch3 = 67107833 / 990423040) ∧
    (CertBranchValid certBranch4 ∧
      certConstant certBranch4 = 31 / 3 ∧
      certSlope certBranch4 = 34 / 49 ∧
      certRadius certBranch4 = 1519 / 486 ∧
      certSlack certBranch4 = 99418 / 177147) ∧
    (certSlack certBranch1 < certSlack certBranch2 ∧
     certSlack certBranch1 < certSlack certBranch3 ∧
     cN 6 = (certSlack certBranch1 : ℝ) / 4 ∧
     cN 6 > (301 : ℝ) / 100000 ∧
     cN 7 = (certSlack certBranch4 : ℝ) / 4 ∧
     cN 7 > (14 : ℝ) / 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d N x a b c hx0 hx1 habc hsuma hsumb
    have hxprod : 0 ≤ x * (1 - x) ∧ x * (1 - x) ≤ 1 / 4 := by
      constructor <;> nlinarith [sq_nonneg (x - 1 / 2)]
    have hterm : ∀ j : Fin d,
        |x * (1 - x) * (a j - (b j - c j))| ≤ (1 / 4 : ℝ) * (a j + b j) := by
      intro j
      rw [abs_mul, abs_of_nonneg hxprod.1]
      have hbc : 0 ≤ b j - c j := by linarith [(habc j).2.2]
      have habs : |a j - (b j - c j)| ≤ a j + b j := by
        rw [abs_le]
        constructor <;> linarith [(habc j).1, (habc j).2.1, (habc j).2.2]
      have ha_nn : 0 ≤ a j + b j := by linarith [(habc j).1, (habc j).2.1, (habc j).2.2]
      nlinarith
    calc
      ∑ j : Fin d, |x * (1 - x) * (a j - (b j - c j))|
          ≤ ∑ j : Fin d, (1 / 4 : ℝ) * (a j + b j) := Finset.sum_le_sum fun j _ => hterm j
      _ = (1 / 4 : ℝ) * ((∑ j, a j) + (∑ j, b j)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = (2 * (N : ℝ) - 1) / 4 := by rw [hsuma, hsumb]; ring
  · intro x a b hx0 hx1 hab
    have h1mx : 0 ≤ 1 - x := by linarith
    have h9 : 0 ≤ 9 - 8 * x ^ 2 := by nlinarith
    have hsq1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
    have hsq2 : Real.sqrt (3 * (1 - x)) ^ 2 = 3 * (1 - x) := Real.sq_sqrt (by linarith)
    have hsq3 : Real.sqrt (9 - 8 * x ^ 2) ^ 2 = 9 - 8 * x ^ 2 := Real.sq_sqrt h9
    have hquad : 2 * ((a * Real.sqrt x + b * Real.sqrt (3 * (1 - x))) ^ 2 + 2 * x * b ^ 2) - 3 =
        (2 * x - 3) * a ^ 2 + (3 - 2 * x) * b ^ 2 +
          4 * a * b * (Real.sqrt x * Real.sqrt (3 * (1 - x))) := by
      nlinarith
    have hcs : ((2 * x - 3) * a ^ 2 + (3 - 2 * x) * b ^ 2 +
        4 * a * b * (Real.sqrt x * Real.sqrt (3 * (1 - x)))) ^ 2 ≤ 9 - 8 * x ^ 2 := by
      have hprod : (Real.sqrt x * Real.sqrt (3 * (1 - x))) ^ 2 = 3 * x * (1 - x) := by
        calc
          (Real.sqrt x * Real.sqrt (3 * (1 - x))) ^ 2
              = Real.sqrt x ^ 2 * Real.sqrt (3 * (1 - x)) ^ 2 := by ring
          _ = x * (3 * (1 - x)) := by rw [hsq1, hsq2]
          _ = 3 * x * (1 - x) := by ring
      have h1 : (9 - 8 * x ^ 2) * (a ^ 2 + b ^ 2) ^ 2 -
          ((2 * x - 3) * (a ^ 2 - b ^ 2) +
            4 * a * b * (Real.sqrt x * Real.sqrt (3 * (1 - x)))) ^ 2 =
          (2 * a * b * (3 - 2 * x) +
            2 * (a ^ 2 - b ^ 2) * (Real.sqrt x * Real.sqrt (3 * (1 - x)))) ^ 2 := by
        linear_combination -4 * (a ^ 2 + b ^ 2) ^ 2 * hprod
      have h2 : (2 * x - 3) * a ^ 2 + (3 - 2 * x) * b ^ 2 =
          (2 * x - 3) * (a ^ 2 - b ^ 2) := by ring
      rw [h2]
      have h3 : 0 ≤ (2 * a * b * (3 - 2 * x) +
          2 * (a ^ 2 - b ^ 2) * (Real.sqrt x * Real.sqrt (3 * (1 - x)))) ^ 2 := sq_nonneg _
      rw [hab] at h1
      linarith
    have hsqrt_le : (2 * x - 3) * a ^ 2 + (3 - 2 * x) * b ^ 2 +
        4 * a * b * (Real.sqrt x * Real.sqrt (3 * (1 - x))) ≤ Real.sqrt (9 - 8 * x ^ 2) := by
      calc
        (2 * x - 3) * a ^ 2 + (3 - 2 * x) * b ^ 2 +
            4 * a * b * (Real.sqrt x * Real.sqrt (3 * (1 - x)))
            ≤ |((2 * x - 3) * a ^ 2 + (3 - 2 * x) * b ^ 2 +
                4 * a * b * (Real.sqrt x * Real.sqrt (3 * (1 - x))))| := le_abs_self _
        _ = Real.sqrt (((2 * x - 3) * a ^ 2 + (3 - 2 * x) * b ^ 2 +
              4 * a * b * (Real.sqrt x * Real.sqrt (3 * (1 - x)))) ^ 2) :=
              (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (9 - 8 * x ^ 2) := Real.sqrt_le_sqrt hcs
    linarith
  · intro hOp xMax hx0 hx1 hhOp
    have h9 : 0 ≤ 9 - 8 * xMax ^ 2 := by nlinarith
    have hsq : Real.sqrt (9 - 8 * xMax ^ 2) ^ 2 = 9 - 8 * xMax ^ 2 := Real.sq_sqrt h9
    constructor
    · intro hgt
      have h1 : (123 : ℝ) / 50 < Real.sqrt (9 - 8 * xMax ^ 2) := by linarith
      have h2 : ((123 : ℝ) / 50) ^ 2 < 9 - 8 * xMax ^ 2 := by
        nlinarith [Real.sqrt_nonneg (9 - 8 * xMax ^ 2)]
      nlinarith
    · intro hgt
      have h1 : (129 : ℝ) / 50 < Real.sqrt (9 - 8 * xMax ^ 2) := by linarith
      have h2 : ((129 : ℝ) / 50) ^ 2 < 9 - 8 * xMax ^ 2 := by
        nlinarith [Real.sqrt_nonneg (9 - 8 * xMax ^ 2)]
      nlinarith
  · intro B Δ L D2 r q hV hΔ hL hr h4r hq hL_le hD2
    exact cert_branch_sound B Δ L D2 r q hV hΔ hL hr h4r hq hL_le hD2
  · unfold CertBranchValid certBranch1 certSlack certUpper certRadius certPenalty certSlope
      certConstant certTarget certZ
    norm_num
  · unfold CertBranchValid certBranch2 certSlack certUpper certRadius certPenalty certSlope
      certConstant certTarget certZ
    norm_num
  · unfold CertBranchValid certBranch3 certSlack certUpper certRadius certPenalty certSlope
      certConstant certTarget certZ
    norm_num
  · unfold CertBranchValid certBranch4 certSlack certUpper certRadius certPenalty certSlope
      certConstant certTarget certZ
    norm_num
  · unfold cN certBranch1 certBranch2 certBranch3 certBranch4 certSlack certUpper certRadius
      certPenalty certSlope certConstant certTarget certZ
    norm_num

end FermionicCLR
