-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FermionicCLR.Core.FockSpace
public import FermionicCLR.Core.CertAndBounds
public import FermionicCLR.Core.Interfaces
import FermionicCLR.LaneA.Sec4HodgeDual
import FermionicCLR.LaneA.Sec4CumulantEngine
import FermionicCLR.LaneA.Sec4LargeNK2
import FermionicCLR.LaneA.Sec4Cert67
import FermionicCLR.LaneA.Sec4SmallN
import FermionicCLR.LaneB.Sec5Schatten4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace FermionicCLR

private theorem c11_two_body_part (S : TwoBodySpectralSystem) :
    S.L ≤ ((S.N : ℝ) + 14) * S.Δ ∧
    S.L ≤ ((S.N : ℝ) + 25 / 2) * S.Δ ∧
    4 * S.D2 ≥ ((S.N : ℝ) - 16) * S.Δ ∧
    (6 ≤ S.N → S.D2 ≥ cN S.N * S.Δ) := by
  have hc03 := c03_cost_function_and_cumulant_engine
  have hc04 := c04_deficit_identity_and_large_n_k2
  have hc05 := c05_exact_rational_cert_n6_n7
  have hN2R : (2 : ℝ) ≤ (S.N : ℝ) := by exact_mod_cast S.hN
  have hN_pos : (0 : ℝ) < (S.N : ℝ) := by linarith
  rcases eq_or_lt_of_le S.hL with hL0 | hLpos
  · have hLzero : S.L = 0 := hL0.symm
    have hD2z := S.hD2_zero hLzero
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hLzero]; exact mul_nonneg (by positivity) S.hΔ
    · rw [hLzero]; exact mul_nonneg (by positivity) S.hΔ
    · nlinarith only [hD2z, hN2R, S.hΔ]
    · intro hN6
      by_cases hN6e : S.N = 6
      · rw [hN6e] at hD2z ⊢
        push_cast at hD2z
        have hc6 : cN 6 = (583561061 : ℝ) / 193730715648 := by unfold cN; rfl
        rw [hc6]; nlinarith only [hD2z, S.hΔ]
      · by_cases hN7e : S.N = 7
        · rw [hN7e] at hD2z ⊢
          push_cast at hD2z
          have hc7 : cN 7 = (49709 : ℝ) / 354294 := by unfold cN; rfl
          rw [hc7]; nlinarith only [hD2z, S.hΔ]
        · have hN8 : 8 ≤ S.N := by omega
          have hN8R : (8 : ℝ) ≤ (S.N : ℝ) := by exact_mod_cast hN8
          have hc_le : 4 * cN S.N ≤ 2 * ((S.N : ℝ) - 1) := by
            have hcdef : cN S.N = ((17 : ℝ) * (S.N : ℝ) ^ 2 - 135 * (S.N : ℝ) + 51) /
                (84 * (S.N : ℝ) - 102) := by
              unfold cN
              cases h : S.N with
              | zero => omega
              | succ m =>
                cases m with
                | zero => omega
                | succ m =>
                  cases m with
                  | zero => omega
                  | succ m =>
                    cases m with
                    | zero => omega
                    | succ m =>
                      cases m with
                      | zero => omega
                      | succ m =>
                        cases m with
                        | zero => omega
                        | succ m =>
                          cases m with
                          | zero => omega
                          | succ m =>
                            cases m with
                            | zero => omega
                            | succ m => simp
            rw [hcdef]
            have hden : 0 < 84 * (S.N : ℝ) - 102 := by linarith
            rw [mul_div_assoc', div_le_iff₀ hden]
            nlinarith
          nlinarith [S.hΔ]
  · -- Positive cumulant `0 < S.L`
    have hK_half := S.hK10 hLpos (S.N : ℝ) ((S.N : ℝ) / 2) (1 / 2) 1
      S.hhOp_le_N le_rfl
      (by split_ifs with h6 h7 <;> [rw [h6]; rw [h7]; skip] <;> norm_num)
      (by norm_num) (by norm_num) (by norm_num) le_rfl (by linarith)
    have hr_le : S.r ≤ 3 * (S.N : ℝ) / 4 := by
      have := hK_half.2.1; linarith
    have havg_le : S.avgf ≤ 2 - 6 * S.r / (3 * (S.N : ℝ)) := by
      have := hK_half.2.2.2.2.1
      rwa [show (S.N : ℝ) + 2 * (S.N : ℝ) = 3 * (S.N : ℝ) by ring] at this
    have hcum := hc03.2.2.2.2.2.2.2.1 S.N S.Δ S.L S.r S.q S.avgf S.hN S.hΔ S.hL S.hr_nonneg
      hr_le havg_le hK_half.2.2.1 hK_half.2.2.2.1
    have hD2_asymp := hc04.2.2.2.2.1 S.N S.Δ S.L S.D2 hcum.2 hK_half.2.2.2.2.2.2.2
    refine ⟨hcum.2, hcum.1, hD2_asymp, ?_⟩
    intro hN6
    by_cases hN6e : S.N = 6
    · have hK13 := S.hK13 hN6e
      have hc6_eq : cN 6 = (certSlack certBranch1 : ℝ) / 4 := hc05.2.2.2.2.2.2.2.2.2.2.1
      have h12 : certSlack certBranch1 < certSlack certBranch2 := hc05.2.2.2.2.2.2.2.2.1
      have h13 : certSlack certBranch1 < certSlack certBranch3 := hc05.2.2.2.2.2.2.2.2.2.1
      by_cases hb1 : S.hOp ≤ 273 / 50
      · have hK := S.hK10 hLpos (273 / 50) (11 / 4) (11 / 40) (68 / 125)
          hb1 (by rw [hN6e]; norm_num) (by simp [hN6e])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hsound := hc05.2.2.2.1 certBranch1 S.Δ S.L S.D2 S.r S.q hc05.2.2.2.2.1.1
          S.hΔ S.hL S.hr_nonneg hK.1
          (by
            have hq := hK.2.2.1
            have ha := hK.2.2.2.2.1
            have hcb : (certConstant certBranch1 : ℝ) = (11 / 4 : ℝ) / (2 * (11 / 40) * (1 - 11 / 40)) + 2 := by
              simp [certConstant, certBranch1]
            have hcs : (certSlope certBranch1 : ℝ) =
                4 / (1 - 11 / 40) * ((11 / 40) / (11 / 4) + (68 / 125) / (273 / 50)) -
                  6 / ((273 / 50 : ℝ) + 2 * (6 : ℝ)) := by
              simp [certSlope, certZ, certBranch1]; ring
            rw [hcb, hcs]; rw [hN6e] at ha; push_cast at ha
            have hsub : 6 * S.r / (273 / 50 + 2 * (6 : ℝ)) =
                6 / (273 / 50 + 2 * (6 : ℝ)) * S.r := by ring
            linarith only [hq, ha, hsub])
          hK.2.2.2.1
          (by
            have hD := hK.2.2.2.2.2.2.1
            rw [hN6e] at hD; push_cast at hD
            have ht : (certTarget certBranch1 : ℝ) = 2 * ((6 : ℝ) - 1) := by
              simp [certTarget, certBranch1]
            have hp : (certPenalty certBranch1 : ℝ) =
                2 * ((6 : ℝ) - 1) / ((273 / 50 : ℝ) + 2 * (6 : ℝ)) ^ 2 := by
              simp [certPenalty, certTarget, certZ, certBranch1]
            rw [ht, hp]
            have hsub : 2 * ((6 : ℝ) - 1) * S.r / (273 / 50 + 2 * 6) ^ 2 =
                2 * ((6 : ℝ) - 1) / (273 / 50 + 2 * 6) ^ 2 * S.r := by ring
            rwa [hsub] at hD)
        rw [hN6e, hc6_eq]; linarith only [hsound]
      · push Not at hb1
        by_cases hb2 : S.hOp ≤ 279 / 50
        · have hx61 : S.xMax < 61 / 100 :=
            (hc05.2.2.1 S.hOp S.xMax S.hxMax_mem.1 S.hxMax_mem.2 hK13).1 hb1
          have hK := S.hK10 hLpos (279 / 50) (11 / 4) (11 / 40) (141 / 250)
            hb2 (by rw [hN6e]; norm_num) (by simp [hN6e])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have havg61 := hK.2.2.2.2.2.1 (61 / 100) (by norm_num) (by norm_num) (le_of_lt hx61)
          have hsound := hc05.2.2.2.1 certBranch2 S.Δ S.L S.D2 S.r S.q hc05.2.2.2.2.2.1.1
            S.hΔ S.hL S.hr_nonneg hK.1
            (by
              have hq := hK.2.2.1
              have hcb : (certConstant certBranch2 : ℝ) =
                  (11 / 4 : ℝ) / (2 * (11 / 40) * (1 - 11 / 40)) + 61 / 100 + (61 / 100 : ℝ) ^ 2 := by
                simp [certConstant, certBranch2]
              have hcs : (certSlope certBranch2 : ℝ) =
                  4 / (1 - 11 / 40) * ((11 / 40) / (11 / 4) + (141 / 250) / (279 / 50)) := by
                simp [certSlope, certBranch2]; ring
              rw [hcb, hcs]; linarith only [hq, havg61])
            hK.2.2.2.1
            (by
              have hD := hK.2.2.2.2.2.2.1
              rw [hN6e] at hD; push_cast at hD
              have ht : (certTarget certBranch2 : ℝ) = 2 * ((6 : ℝ) - 1) := by
                simp [certTarget, certBranch2]
              have hp : (certPenalty certBranch2 : ℝ) =
                  2 * ((6 : ℝ) - 1) / ((279 / 50 : ℝ) + 2 * (6 : ℝ)) ^ 2 := by
                simp [certPenalty, certTarget, certZ, certBranch2]
              rw [ht, hp]
              have hsub : 2 * ((6 : ℝ) - 1) * S.r / (279 / 50 + 2 * 6) ^ 2 =
                  2 * ((6 : ℝ) - 1) / (279 / 50 + 2 * 6) ^ 2 * S.r := by ring
              rwa [hsub] at hD)
          have h12R : (certSlack certBranch1 : ℝ) < (certSlack certBranch2 : ℝ) := by
            exact_mod_cast h12
          rw [hN6e, hc6_eq]; nlinarith only [hsound, h12R, S.hΔ]
        · push Not at hb2
          have hx55 : S.xMax < 11 / 20 :=
            (hc05.2.2.1 S.hOp S.xMax S.hxMax_mem.1 S.hxMax_mem.2 hK13).2 hb2
          have hK := S.hK10 hLpos 6 (11 / 4) (11 / 40) (16 / 25)
            (by have := S.hhOp_le_N; rw [hN6e] at this; exact_mod_cast this)
            (by rw [hN6e]; norm_num) (by simp [hN6e])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          have havg55 := hK.2.2.2.2.2.1 (11 / 20) (by norm_num) (by norm_num) (le_of_lt hx55)
          have hsound := hc05.2.2.2.1 certBranch3 S.Δ S.L S.D2 S.r S.q hc05.2.2.2.2.2.2.1.1
            S.hΔ S.hL S.hr_nonneg hK.1
            (by
              have hq := hK.2.2.1
              have hcb : (certConstant certBranch3 : ℝ) =
                  (11 / 4 : ℝ) / (2 * (11 / 40) * (1 - 11 / 40)) + 11 / 20 + (11 / 20 : ℝ) ^ 2 := by
                simp [certConstant, certBranch3]
              have hcs : (certSlope certBranch3 : ℝ) =
                  4 / (1 - 11 / 40) * ((11 / 40) / (11 / 4) + (16 / 25) / 6) := by
                simp [certSlope, certBranch3]; ring
              rw [hcb, hcs]; linarith only [hq, havg55])
            hK.2.2.2.1
            (by
              have hD := hK.2.2.2.2.2.2.1
              rw [hN6e] at hD; push_cast at hD
              have ht : (certTarget certBranch3 : ℝ) = 2 * ((6 : ℝ) - 1) := by
                simp [certTarget, certBranch3]
              have hp : (certPenalty certBranch3 : ℝ) =
                  2 * ((6 : ℝ) - 1) / ((6 : ℝ) + 2 * (6 : ℝ)) ^ 2 := by
                simp [certPenalty, certTarget, certZ, certBranch3]
              rw [ht, hp]
              have hsub : 2 * ((6 : ℝ) - 1) * S.r / (6 + 2 * 6) ^ 2 =
                  2 * ((6 : ℝ) - 1) / (6 + 2 * 6) ^ 2 * S.r := by ring
              rwa [hsub] at hD)
          have h13R : (certSlack certBranch1 : ℝ) < (certSlack certBranch3 : ℝ) := by
            exact_mod_cast h13
          rw [hN6e, hc6_eq]; nlinarith only [hsound, h13R, S.hΔ]
    · by_cases hN7e : S.N = 7
      · have hK := S.hK10 hLpos 7 (7 / 2) (3 / 10) (3 / 5)
          (by have := S.hhOp_le_N; rw [hN7e] at this; exact_mod_cast this)
          (by rw [hN7e]; norm_num) (by simp [hN7e])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hsound := hc05.2.2.2.1 certBranch4 S.Δ S.L S.D2 S.r S.q hc05.2.2.2.2.2.2.2.1.1
          S.hΔ S.hL S.hr_nonneg hK.1
          (by
            have hq := hK.2.2.1
            have ha := hK.2.2.2.2.1
            rw [hN7e] at ha; push_cast at ha
            have hcb : (certConstant certBranch4 : ℝ) =
                (7 / 2 : ℝ) / (2 * (3 / 10) * (1 - 3 / 10)) + 2 := by
              simp [certConstant, certBranch4]
            have hcs : (certSlope certBranch4 : ℝ) =
                4 / (1 - 3 / 10) * ((3 / 10) / (7 / 2) + (3 / 5) / 7) -
                  6 / ((7 : ℝ) + 2 * (7 : ℝ)) := by
              simp [certSlope, certZ, certBranch4]; ring
            rw [hcb, hcs]
            have hsub : 6 * S.r / (7 + 2 * (7 : ℝ)) =
                6 / (7 + 2 * (7 : ℝ)) * S.r := by ring
            linarith only [hq, ha, hsub])
          hK.2.2.2.1
          (by
            have hD := hK.2.2.2.2.2.2.1
            rw [hN7e] at hD; push_cast at hD
            have ht : (certTarget certBranch4 : ℝ) = 2 * ((7 : ℝ) - 1) := by
              simp [certTarget, certBranch4]
            have hp : (certPenalty certBranch4 : ℝ) =
                2 * ((7 : ℝ) - 1) / ((7 : ℝ) + 2 * (7 : ℝ)) ^ 2 := by
              simp [certPenalty, certTarget, certZ, certBranch4]
            rw [ht, hp]
            have hsub : 2 * ((7 : ℝ) - 1) * S.r / (7 + 2 * 7) ^ 2 =
                2 * ((7 : ℝ) - 1) / (7 + 2 * 7) ^ 2 * S.r := by ring
            rwa [hsub] at hD)
        have hc7_eq : cN 7 = (certSlack certBranch4 : ℝ) / 4 := hc05.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hN7e, hc7_eq]; linarith only [hsound]
      · have hN8 : 8 ≤ S.N := by omega
        have hK := S.hK10 hLpos (S.N : ℝ) ((S.N : ℝ) / 2) (3 / 10) (3 / 5)
          S.hhOp_le_N le_rfl (by simp [show S.N ≠ 6 by omega, show S.N ≠ 7 by omega])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
        have havg8 : S.avgf ≤ 2 - 6 * S.r / (3 * (S.N : ℝ)) := by
          have := hK.2.2.2.2.1
          rwa [show (S.N : ℝ) + 2 * (S.N : ℝ) = 3 * (S.N : ℝ) by ring] at this
        exact (hc04.2.2.2.2.2.1 S.N S.Δ S.L S.D2 S.r S.q S.avgf hN8 S.hΔ S.hL S.hr_nonneg
          hK.1 havg8 hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2.2.2.2).2

private theorem c11_small_n_part (S : SmallNExteriorSystem) :
    (S.N = 3 ∨ S.N = 4 ∨ S.N = 5 → S.D2 ≥ cN S.N * S.Δ) ∧
    (S.N = 6 → S.D3 ≥ (66 : ℝ) / 209 * S.Δ) ∧
    (S.N = 7 → S.D3 ≥ (5 / 8 : ℝ) * S.Δ) := by
  have hc06 := c06_small_n_bootstrap_and_middle_cuts
  refine ⟨?_, ?_, ?_⟩
  · rintro (h3 | h4 | h5)
    · have heq := hc06.1 S.P1 S.P2 (S.hN3 h3)
      rw [S.hD2_def, S.hΔ_def, h3]; norm_num at heq ⊢; linarith
    · obtain ⟨Λ4, hΛ4_ge, hthis, hseq⟩ := S.hN4 h4
      have hΛ4_le : Λ4 ≤ max 6 (13 * Real.sqrt Λ4 / 6) := by
        by_contra hlt
        push Not at hlt
        set ε : ℝ := Λ4 - max 6 (13 * Real.sqrt Λ4 / 6)
        have hε_pos : 0 < ε := by linarith
        obtain ⟨P2', Δ', D2', hΔ'0, hΔ'4, hD2', hP2'_gt, hcon⟩ := hseq ε hε_pos
        have h8P2 : 8 * P2' - 48 ≤ (-12 + 13 * Real.sqrt Λ4 / 3) * Δ' := by
          rw [hD2'] at hcon; linarith
        have hP2'_le : P2' ≤ max 6 (13 * Real.sqrt Λ4 / 6) := by
          by_cases hc : 13 * Real.sqrt Λ4 / 3 ≤ 12
          · have h1 : (-12 + 13 * Real.sqrt Λ4 / 3) * Δ' ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) hΔ'0
            exact le_trans (by linarith : P2' ≤ 6) (le_max_left _ _)
          · push Not at hc
            have h1 : (-12 + 13 * Real.sqrt Λ4 / 3) * Δ' ≤ (-12 + 13 * Real.sqrt Λ4 / 3) * 4 :=
              mul_le_mul_of_nonneg_left hΔ'4 (by linarith)
            exact le_trans (by linarith : P2' ≤ 13 * Real.sqrt Λ4 / 6) (le_max_right _ _)
        linarith
      have hΛ4_eq : Λ4 = 6 := hc06.2.2.1 Λ4 hΛ4_ge hΛ4_le
      rw [hΛ4_eq] at hthis
      rw [h4]
      exact (hc06.2.2.2.1 S.Δ S.D2 S.hΔ_nonneg hthis).1
    · have h5b := hc06.2.2.2.2.1 S.P1 S.P2 (S.hN5 h5)
      rw [S.hD2_def, S.hΔ_def, h5]; exact h5b
  · intro h6
    obtain ⟨h6a, h6b⟩ := S.hN6 h6
    have hres := hc06.2.2.2.2.2.1 S.P1 S.P2 S.P3 h6a (by
      rw [S.hΔ_def, S.hD2_def, S.hD3_def, h6] at h6b
      simpa using h6b)
    rw [S.hD3_def, S.hΔ_def, h6]
    exact hres.2.2
  · intro h7
    have h7b := hc06.2.2.2.2.2.2.1 S.P1 S.P3 (S.hN7 h7)
    rw [S.hD3_def, S.hΔ_def, h7]
    exact h7b

private theorem c11_fixed_cut_part (k : ℕ) (I : FixedCutRigidityInterface k) (hk : 2 ≤ k) :
    ∃ N0 : ℕ, k < N0 ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ), N0 ≤ N → ∀ (s : I.State N),
        (Nat.choose N k : ℝ) - I.Pk s ≥
          c * (Nat.choose (N - 1) (k - 1) : ℝ) * I.excMean s := by
  by_contra hno
  push Not at hno
  have hbad : ∀ n : ℕ, ∃ N : ℕ, ∃ s : I.State N,
      k + 1 + n ≤ N ∧
      (Nat.choose N k : ℝ) - I.Pk s <
        (1 / ((n : ℝ) + 1)) * (Nat.choose (N - 1) (k - 1) : ℝ) * I.excMean s := by
    intro n
    obtain ⟨N, hNge, s, hlt⟩ := hno (k + 1 + n) (by omega) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨N, s, hNge, hlt⟩
  choose Nseq sseq hNge hlt using hbad
  have hinf : ∀ M : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, M ≤ Nseq n := fun M =>
    ⟨M, fun n hn => le_trans (by omega) (hNge n)⟩
  have hm_pos : ∀ n : ℕ, 0 < I.excMean (sseq n) := by
    intro n
    rcases eq_or_lt_of_le (I.hm_bounds (sseq n)).1 with hm0 | hmpos
    · exfalso
      have hsl := I.hSlater_zero (sseq n) hm0.symm
      have h := hlt n
      rw [hsl, ← hm0] at h
      simp at h
    · exact hmpos
  have hch_kN : ∀ n : ℕ,
      (k : ℝ) * (Nat.choose (Nseq n) k : ℝ) =
        (Nseq n : ℝ) * (Nat.choose (Nseq n - 1) (k - 1) : ℝ) := by
    intro n
    have hNk : k < Nseq n := by have := hNge n; omega
    have hnat : k * Nat.choose (Nseq n) k = Nseq n * Nat.choose (Nseq n - 1) (k - 1) := by
      rcases k with _ | k'
      · omega
      · rcases hN : Nseq n with _ | N'
        · omega
        · simp only [Nat.add_sub_cancel]
          have := Nat.add_one_mul_choose_eq N' k'
          linarith
    exact_mod_cast hnat
  have hch_pos : ∀ n : ℕ, (0 : ℝ) < (Nat.choose (Nseq n) k : ℝ) := by
    intro n
    have hNk : k ≤ Nseq n := by have := hNge n; omega
    exact_mod_cast Nat.choose_pos hNk
  have hch1_pos : ∀ n : ℕ, (0 : ℝ) < (Nat.choose (Nseq n - 1) (k - 1) : ℝ) := by
    intro n
    have hNk : k - 1 ≤ Nseq n - 1 := by have := hNge n; omega
    exact_mod_cast Nat.choose_pos hNk
  have hratio_lower : ∀ n : ℕ,
      1 - (k : ℝ) / ((n : ℝ) + 1) ≤ I.Pk (sseq n) / (Nat.choose (Nseq n) k : ℝ) := by
    intro n
    have h1 := hlt n
    have hmle := (I.hm_bounds (sseq n)).2
    have hrhs : (1 / ((n : ℝ) + 1)) * (Nat.choose (Nseq n - 1) (k - 1) : ℝ) * I.excMean (sseq n) ≤
        ((k : ℝ) / ((n : ℝ) + 1)) * (Nat.choose (Nseq n) k : ℝ) := by
      have ha : (Nat.choose (Nseq n - 1) (k - 1) : ℝ) * I.excMean (sseq n) ≤
          (Nat.choose (Nseq n - 1) (k - 1) : ℝ) * (Nseq n : ℝ) :=
        mul_le_mul_of_nonneg_left hmle (le_of_lt (hch1_pos n))
      have hb : (Nat.choose (Nseq n - 1) (k - 1) : ℝ) * (Nseq n : ℝ) =
          (k : ℝ) * (Nat.choose (Nseq n) k : ℝ) := by linarith [hch_kN n]
      have hc : (1 / ((n : ℝ) + 1)) * ((Nat.choose (Nseq n - 1) (k - 1) : ℝ) * I.excMean (sseq n)) ≤
          (1 / ((n : ℝ) + 1)) * ((k : ℝ) * (Nat.choose (Nseq n) k : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith [show (1 / ((n : ℝ) + 1)) * ((k : ℝ) * (Nat.choose (Nseq n) k : ℝ)) =
        ((k : ℝ) / ((n : ℝ) + 1)) * (Nat.choose (Nseq n) k : ℝ) by ring]
    have h2 : (Nat.choose (Nseq n) k : ℝ) - I.Pk (sseq n) ≤
        ((k : ℝ) / ((n : ℝ) + 1)) * (Nat.choose (Nseq n) k : ℝ) := by linarith
    have h3 : (1 - (k : ℝ) / ((n : ℝ) + 1)) * (Nat.choose (Nseq n) k : ℝ) ≤ I.Pk (sseq n) := by
      linarith
    rwa [le_div_iff₀ (hch_pos n)]
  have hrig := I.hRigidity Nseq sseq hinf
  have hconv1 : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      |I.Pk (sseq n) / (Nat.choose (Nseq n) k : ℝ) - 1| ≤ ε := by
    intro ε hε
    obtain ⟨n1, hn1⟩ := hrig.1 ε hε
    obtain ⟨n2, hn2⟩ := exists_nat_gt ((k : ℝ) / ε)
    refine ⟨max n1 n2, fun n hn => ?_⟩
    have hup := hn1 n (le_trans (le_max_left _ _) hn)
    have hn2' : n2 ≤ n := le_trans (le_max_right _ _) hn
    have hkn : (k : ℝ) / ((n : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (k : ℝ) / ε < (n : ℝ) + 1 := by
        have h2 : (n2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2'
        linarith
      rw [div_lt_iff₀ hε] at h1
      linarith
    have hlo := hratio_lower n
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hDelta0 := hrig.2 hconv1
  set c0 : ℝ := min ((1 : ℝ) / 2) (2 / (k : ℝ))
  have hc0_pos : 0 < c0 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    exact lt_min (by norm_num) (by positivity)
  obtain ⟨n3, hn3⟩ := I.hLocal Nseq sseq hinf hm_pos hDelta0 (c0 / 2) (by linarith)
  obtain ⟨n4, hn4⟩ := exists_nat_gt (2 / c0)
  let n := max n3 n4
  have hloc := hn3 n (le_max_left _ _)
  have hbad_n := hlt n
  have hden_pos : 0 < (Nat.choose (Nseq n - 1) (k - 1) : ℝ) * I.excMean (sseq n) :=
    mul_pos (hch1_pos n) (hm_pos n)
  have hbad_div : ((Nat.choose (Nseq n) k : ℝ) - I.Pk (sseq n)) /
      ((Nat.choose (Nseq n - 1) (k - 1) : ℝ) * I.excMean (sseq n)) < 1 / ((n : ℝ) + 1) := by
    rw [div_lt_iff₀ hden_pos]
    linarith
  have h1n_lt : 1 / ((n : ℝ) + 1) < c0 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 2 / c0 < (n : ℝ) + 1 := by
      have h2 : (n4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right n3 n4
      linarith
    rw [div_lt_iff₀ hc0_pos] at h1
    linarith
  linarith

/-- **C11 (Section 1.2 — Synthesis of All Five Headline Theorems: Theorems 1.1–1.5):**
1. **Theorems 1.1 & 1.2 on `TwoBodySpectralSystem`:** for every `TwoBodySpectralSystem` (`N ≥ 2`),
   `L ≤ (N + 14) Δ`, `L ≤ (N + 25/2) Δ`, `4 D₂ ≥ (N - 16) Δ`, and for `N ≥ 6`, `D₂ ≥ cN N · Δ`.
2. **Theorems 1.1 & 1.3(1) on `SmallNExteriorSystem`:** for `N ∈ {3, 4, 5}`, `D₂ ≥ cN N · Δ`
   (deriving `Λ₄ = 6` non-circularly from the supremum bootstrap in `S.hN4` at `N = 4`);
   for `N = 6`, `D₃ ≥ (66/209) Δ`; for `N = 7`, `D₃ ≥ (5/8) Δ`.
3. **Theorem 1.3(2) (unconditional on `Fock d` in natural orbitals):** for every `d ≥ N` and
   unit `N`-particle `ψ` with `IsNaturalBasis ψ`, `Δ(⋆ψ) = Δ(ψ)` and
   `D₂(⋆ψ) = D₂(ψ) + (d - 2N) Δ(ψ)`.
4. **Theorem 1.4 on `ThreeBodyTransferSystem` (`N ≥ 1000`, `Δ > 0`):** strict positivity `D₃ > 0`.
5. **Theorem 1.5 sequential-contradiction deduction on `FixedCutRigidityInterface k` (`k ≥ 2`):**
   there exist uniform `N₀ > k` and `c > 0` (preceding `N` and state) such that
   `C(N, k) - P_k(s) ≥ c · C(N - 1, k - 1) · m(s)` for all `N ≥ N₀` and all `s`. -/
theorem c11_headline_theorems_synthesis :
    (∀ S : TwoBodySpectralSystem,
      S.L ≤ ((S.N : ℝ) + 14) * S.Δ ∧
      S.L ≤ ((S.N : ℝ) + 25 / 2) * S.Δ ∧
      4 * S.D2 ≥ ((S.N : ℝ) - 16) * S.Δ ∧
      (6 ≤ S.N → S.D2 ≥ cN S.N * S.Δ)) ∧
    (∀ S : SmallNExteriorSystem,
      (S.N = 3 ∨ S.N = 4 ∨ S.N = 5 → S.D2 ≥ cN S.N * S.Δ) ∧
      (S.N = 6 → S.D3 ≥ (66 : ℝ) / 209 * S.Δ) ∧
      (S.N = 7 → S.D3 ≥ (5 / 8 : ℝ) * S.Δ)) ∧
    (∀ (d N : ℕ) (ψ : Fock d),
      N ≤ d → IsUnitState ψ → IsNParticle d N ψ → IsNaturalBasis ψ →
      Delta1 (d - N) (hodgeStar ψ) = Delta1 N ψ ∧
      D2 (d - N) (hodgeStar ψ) = D2 N ψ + ((d : ℝ) - 2 * (N : ℝ)) * Delta1 N ψ) ∧
    (∀ S : ThreeBodyTransferSystem, 0 < S.D3) ∧
    (∀ (k : ℕ) (I : FixedCutRigidityInterface k), 2 ≤ k →
      ∃ N0 : ℕ, k < N0 ∧ ∃ c : ℝ, 0 < c ∧
        ∀ (N : ℕ), N0 ≤ N → ∀ (s : I.State N),
          (Nat.choose N k : ℝ) - I.Pk s ≥
            c * (Nat.choose (N - 1) (k - 1) : ℝ) * I.excMean s) := by
  refine ⟨c11_two_body_part, c11_small_n_part, ?_, ?_, c11_fixed_cut_part⟩
  · intro d N ψ hNd hunit hN hnat
    have h := c02_hodge_particle_hole_and_disjoint_slater.2.2.2.2.1 d N ψ hNd hunit hN hnat
    exact ⟨h.2.1, h.2.2.2⟩
  · intro S
    exact (c08_k3_uncentered_and_schatten4_closure.2.2.2.2 S).2

end FermionicCLR
