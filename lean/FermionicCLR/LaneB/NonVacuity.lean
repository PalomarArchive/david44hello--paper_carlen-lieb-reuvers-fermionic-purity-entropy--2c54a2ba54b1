-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FermionicCLR.Core.Interfaces
import FermionicCLR.LaneB.Sec6LocalEntropy
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace FermionicCLR

private noncomputable def witnessTwoBody (N : ℕ) (hN : 2 ≤ N) : TwoBodySpectralSystem :=
  { N := N
    hN := hN
    Δ := 0
    L := 0
    D2 := 0
    hOp := 0
    xMax := 0
    r := 0
    q := 0
    avgf := 0
    hΔ := le_rfl
    hL := le_rfl
    hhOp_nonneg := le_rfl
    hhOp_le_N := Nat.cast_nonneg N
    hxMax_mem := ⟨le_rfl, by norm_num⟩
    hr_nonneg := le_rfl
    hq_nonneg := le_rfl
    hD2_zero := fun _ => by norm_num
    hK10 := fun h0 => False.elim (lt_irrefl 0 h0)
    hK13 := fun _ => by positivity }

private noncomputable def witnessSmallN (N : ℕ) : SmallNExteriorSystem :=
  { N := N
    P1 := (N : ℝ)
    P2 := (Nat.choose N 2 : ℝ)
    P3 := (Nat.choose N 3 : ℝ)
    Δ := 0
    D2 := 0
    D3 := 0
    hΔ_def := by ring
    hD2_def := by ring
    hD3_def := by ring
    hΔ_nonneg := le_rfl
    hN3 := fun h => by subst h; norm_num [Nat.choose]
    hN4 := fun _ => by
      refine ⟨6, le_rfl, by norm_num, ?_⟩
      intro ε hε
      exact ⟨6, 0, 0, le_rfl, by norm_num, by ring, by linarith, by norm_num⟩
    hN5 := fun h => by subst h; norm_num [Nat.choose]
    hN6 := fun h => by subst h; norm_num [Nat.choose]
    hN7 := fun h => by subst h; norm_num [Nat.choose] }

private theorem nv_choose_two (N : ℕ) (hN : 2 ≤ N) :
    (Nat.choose N 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have hnat : Nat.choose N 2 * 2 = N * (N - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self N).two_dvd]
  have hR : (Nat.choose N 2 : ℝ) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    have := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at this
    exact this
  linarith

private theorem nv_choose_three (N : ℕ) (hN : 3 ≤ N) :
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

private noncomputable def witnessThreeBody (N : ℕ) (hN : 1000 ≤ N) : ThreeBodyTransferSystem :=
  let Nr : ℝ := (N : ℝ)
  let Δ : ℝ := Nr / 2
  let D2 : ℝ := Nr * Δ / 2
  let τ2 : ℝ := (Nr - 1) * Δ - D2
  let τ3 : ℝ := (4 / 9 : ℝ) * τ2 * (τ2 / Δ - 1)
  let D3 : ℝ := (Nat.choose (N - 1) 2 : ℝ) * Δ - (Nr - 2) * τ2 + τ3
  have hN1000R : (1000 : ℝ) ≤ Nr := by simp only [Nr]; exact_mod_cast hN
  have hΔ_pos : 0 < Δ := by simp only [Δ]; linarith
  have hτ2_eq : τ2 = (Nr / 2 - 1) * Δ := by simp only [τ2, D2]; ring
  have hτ2_nn : 0 ≤ τ2 := by rw [hτ2_eq]; nlinarith
  have hD3_val : D3 = ((Nr - 2) / 2 + (Nr - 2) * (Nr - 4) / 9) * Δ := by
    have hch : (Nat.choose (N - 1) 2 : ℝ) = (Nr - 1) * (Nr - 2) / 2 := by
      rw [nv_choose_two (N - 1) (by omega), Nat.cast_sub (by omega : 1 ≤ N)]
      simp only [Nr]; push_cast; ring
    have hdiv : τ2 / Δ = Nr / 2 - 1 := by
      rw [hτ2_eq, mul_div_cancel_right₀ _ (ne_of_gt hΔ_pos)]
    simp only [D3, τ3, hch, hdiv]
    rw [hτ2_eq]
    ring
  { N := N
    hN := hN
    Δ := Δ
    hΔ := hΔ_pos
    P1 := Nr / 2
    P2 := (Nat.choose N 2 : ℝ) - D2
    P3 := (Nat.choose N 3 : ℝ) - D3
    D2 := D2
    D3 := D3
    τ2 := τ2
    τ3 := τ3
    L := Nr * Δ
    v := 0
    s3 := Nr / 2
    s4 := 0
    h := Nr
    J := 4 * ((Nat.choose N 2 : ℝ) - D2)
    RH := 0
    TpH := 0
    J0 := 0
    trH3 := 0
    trAZH := 0
    trKH3 := 0
    P1zeta := 0
    hP1_def := by simp only [Δ, Nr]; ring
    hP1_pos := by linarith
    hD2_def := by ring
    hD3_def := by ring
    hP3_nonneg := by
      rw [nv_choose_three N (by omega), hD3_val]
      simp only [Δ, Nr] at *
      nlinarith
    hτ2_def := rfl
    hτ2_nonneg := hτ2_nn
    hD3_transfer := rfl
    hτ3_cs := by
      have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
      simp only [τ3]
      have heq : (4 * τ2) ^ 2 = Δ * (36 * ((4 / 9 : ℝ) * τ2 * (τ2 / Δ - 1)) + 16 * τ2) := by
        field_simp [hΔ_ne]; ring
      exact le_of_eq heq
    hL_nonneg := by positivity
    hL_cumulant := by nlinarith
    hL_quad := by
      have hrtL : Real.sqrt (Nr * Δ) = Nr / Real.sqrt 2 := by
        have h1 : Nr * Δ = (Nr / Real.sqrt 2) ^ 2 := by
          simp only [Δ, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
        rw [h1, Real.sqrt_sq (by positivity)]
      rw [hrtL]
      have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have h2 : (1 + 2 * Real.sqrt 2) * (Nr / Real.sqrt 2) = (2 + 1 / Real.sqrt 2) * Nr := by
        field_simp [ne_of_gt hrt2_pos]
        nlinarith [hrt2_sq]
      rw [h2]
      have hpos : 0 < 1 / Real.sqrt 2 := by positivity
      nlinarith
    hv_nonneg := le_rfl
    hv_var := by simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero, add_zero]; positivity
    hT4 := by simp only [D2, Δ]; ring
    hs34 := by linarith
    hJ_def := rfl
    hh_bounds := ⟨by linarith, le_rfl⟩
    hRH_nonneg := le_rfl
    hTpH_nonneg := le_rfl
    hJ0_nonneg := le_rfl
    hP1zeta_nonneg := le_rfl
    hRegimeII := fun hlt => by
      exfalso
      have : D2 ≥ (Nr / 4 + 1 / 10) * Δ := by simp only [D2]; nlinarith
      linarith }

private noncomputable def witnessFixedCut (k : ℕ) (hk : 2 ≤ k) : FixedCutRigidityInterface k :=
  { State := fun _ => Bool
    Pk := fun {N} b =>
      if b then (Nat.choose N k : ℝ) - (Nat.choose (N - 1) (k - 1) : ℝ)
      else (Nat.choose N k : ℝ)
    Delta := fun b => if b then 1 else 0
    excMean := fun {N} b => if b then (if N = 0 then 0 else 1) else 0
    hDelta_nonneg := fun b => by cases b <;> norm_num
    hm_bounds := fun {N} b => by
      cases b
      · exact ⟨le_rfl, Nat.cast_nonneg N⟩
      · by_cases hN : N = 0
        · simp [hN]
        · simp only [hN, ↓reduceIte]
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
          exact ⟨by norm_num, this⟩
    hSlater_zero := fun {N} b hm0 => by
      cases b
      · simp
      · by_cases hN : N = 0
        · subst hN
          have hc1 : Nat.choose 0 k = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have hc2 : Nat.choose 0 (k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hc1, hc2]
        · simp [hN] at hm0
    hRigidity := by
      intro Nseq sseq hinf
      constructor
      · intro ε hε
        obtain ⟨n₀, hn₀⟩ := hinf k
        refine ⟨n₀, fun n hn => ?_⟩
        have hNk : k ≤ Nseq n := hn₀ n hn
        have hch_pos : (0 : ℝ) < (Nat.choose (Nseq n) k : ℝ) := by
          exact_mod_cast Nat.choose_pos hNk
        have hle1 : (if sseq n then (Nat.choose (Nseq n) k : ℝ) - (Nat.choose (Nseq n - 1) (k - 1) : ℝ)
            else (Nat.choose (Nseq n) k : ℝ)) / (Nat.choose (Nseq n) k : ℝ) ≤ 1 := by
          rw [div_le_one hch_pos]
          cases sseq n
          · simp
          · simp only [↓reduceIte]
            linarith [Nat.cast_nonneg (α := ℝ) (Nat.choose (Nseq n - 1) (k - 1))]
        linarith
      · intro _ ε hε
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
        obtain ⟨n₀, hn₀⟩ := hinf (max M 1)
        refine ⟨n₀, fun n hn => ?_⟩
        have hNM : M ≤ Nseq n := le_trans (le_max_left _ _) (hn₀ n hn)
        have hN1 : 1 ≤ Nseq n := le_trans (le_max_right _ _) (hn₀ n hn)
        have hN_pos : (0 : ℝ) < (Nseq n : ℝ) := by exact_mod_cast hN1
        have h1N : 1 / (Nseq n : ℝ) ≤ ε := by
          rw [div_le_iff₀ hN_pos]
          have h1 : 1 / ε < (Nseq n : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hNM)
          rw [div_lt_iff₀ hε] at h1
          linarith
        cases sseq n
        · simp; linarith
        · simp only [↓reduceIte]; exact h1N
    hLocal := by
      intro Nseq sseq hinf hmpos _ ε hε
      obtain ⟨n₀, hn₀⟩ := hinf k
      refine ⟨n₀, fun n hn => ?_⟩
      have hNk : k ≤ Nseq n := hn₀ n hn
      have hN0 : Nseq n ≠ 0 := by omega
      have hsb : sseq n = true := by
        have hmp := hmpos n
        cases hs : sseq n
        · simp [hs] at hmp
        · rfl
      simp only [hsb, hN0, ↓reduceIte, mul_one, sub_sub_cancel]
      have hch_pos : (0 : ℝ) < (Nat.choose (Nseq n - 1) (k - 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (show k - 1 ≤ Nseq n - 1 by omega)
      rw [div_self (ne_of_gt hch_pos)]
      have hmin : min ((1 : ℝ) / 2) (2 / (k : ℝ)) ≤ 1 / 2 := min_le_left _ _
      linarith }

private noncomputable def witnessMixedSlater (M : ℕ) (hM : 1 ≤ M) :
    MixedStateRDMSystem (Fin 1) (Fin M) (Fin M) :=
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  { M := M
    hM := hM
    w := fun _ => 1
    hw_pos := fun _ => one_pos
    hw_sum := by simp
    rhoK := fun _ _ => (((1 : ℝ) / (M : ℝ) : ℝ) : ℂ)
    isSlater := fun _ => True
    hPure := fun _ => by
      have hsum : (∑ _i : Fin M, ‖(((1 : ℝ) / (M : ℝ) : ℝ) : ℂ)‖ ^ 2) = (1 : ℝ) / (M : ℝ) := by
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hM_pos),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hM_ne]
      exact ⟨le_of_eq hsum, ⟨fun _ => trivial, fun _ => hsum⟩⟩
    evals := fun _ => (1 : ℝ) / (M : ℝ)
    hevals_nonneg := fun _ => by positivity
    hevals_sum := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hM_ne]
    hevals_sq := by
      simp only [Fin.sum_univ_one, Complex.ofReal_one, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (div_pos one_pos hM_pos)]
    hSlaterFlat := fun _ _ _ _ => rfl }

private noncomputable def witnessMixedGap (M : ℕ) (hM : 1 ≤ M) :
    MixedStateRDMSystem (Fin 2) (Fin (M + 1)) (Fin (M + 1)) :=
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  let rho : Fin 2 → Fin (M + 1) → ℂ := fun a i =>
    if a = 0 then (if i.val < M then (((1 : ℝ) / (M : ℝ) : ℝ) : ℂ) else 0)
    else (if 1 ≤ i.val then (((1 : ℝ) / (M : ℝ) : ℝ) : ℂ) else 0)
  let ev : Fin (M + 1) → ℝ := fun i =>
    if i.val = 0 then (1 : ℝ) / (2 * (M : ℝ))
    else if i.val = M then (1 : ℝ) / (2 * (M : ℝ))
    else (1 : ℝ) / (M : ℝ)
  have hmix : ∀ i : Fin (M + 1),
      ((1 / 2 : ℝ) : ℂ) * rho 0 i + ((1 / 2 : ℝ) : ℂ) * rho 1 i = (ev i : ℂ) := by
    intro i
    by_cases h0 : i.val = 0
    · have hlt : 0 < M := by omega
      simp only [rho, ev, h0, hlt, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        show ¬ (1 ≤ (0 : ℕ)) by omega, mul_zero, add_zero]
      push_cast; field_simp [hM_ne]
    · by_cases hM_eq : i.val = M
      · have hne0 : M ≠ 0 := by omega
        have h1M : 1 ≤ M := by omega
        have hnlt : ¬ (M < M) := lt_irrefl M
        simp only [rho, ev, hM_eq, hne0, h1M, hnlt, ↓reduceIte, Fin.one_eq_zero_iff,
          Nat.reduceEqDiff, mul_zero, zero_add]
        push_cast; field_simp [hM_ne]
      · have hlt : i.val < M := by omega
        have hge : 1 ≤ i.val := by omega
        simp only [rho, ev, hlt, hge, h0, hM_eq, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
        push_cast; field_simp [hM_ne]; ring
  have hcard_lt : (Finset.univ.filter (fun i : Fin (M + 1) => i.val < M)).card = M := by
    have hbij : (Finset.univ.filter (fun i : Fin (M + 1) => i.val < M)).card =
        (Finset.univ : Finset (Fin M)).card :=
      Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩, by simp, by ext; rfl⟩)
    simpa using hbij
  have hcard_ge : (Finset.univ.filter (fun i : Fin (M + 1) => 1 ≤ i.val)).card = M := by
    have hbij : (Finset.univ.filter (fun i : Fin (M + 1) => 1 ≤ i.val)).card =
        (Finset.univ : Finset (Fin M)).card :=
      Finset.card_bij (fun i hi => ⟨i.val - 1, by have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨j.val + 1, by omega⟩, by simp, by ext; simp⟩)
    simpa using hbij
  { M := M
    hM := hM
    w := fun _ => 1 / 2
    hw_pos := fun _ => by norm_num
    hw_sum := by rw [Fin.sum_univ_two]; norm_num
    rhoK := rho
    isSlater := fun _ => True
    hPure := fun a => by
      have hsum : (∑ i : Fin (M + 1), ‖rho a i‖ ^ 2) = (1 : ℝ) / (M : ℝ) := by
        by_cases ha : a = 0
        · have h1 : ∀ i : Fin (M + 1),
              ‖rho a i‖ ^ 2 = if i.val < M then ((1 : ℝ) / (M : ℝ)) ^ 2 else 0 := by
            intro i; simp only [rho, ha, ↓reduceIte]; split_ifs
            · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hM_pos)]
            · norm_num
          rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_filter,
            Finset.sum_const, hcard_lt, nsmul_eq_mul]
          field_simp [hM_ne]
        · have h1 : ∀ i : Fin (M + 1),
              ‖rho a i‖ ^ 2 = if 1 ≤ i.val then ((1 : ℝ) / (M : ℝ)) ^ 2 else 0 := by
            intro i; simp only [rho, ha, ↓reduceIte]; split_ifs
            · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hM_pos)]
            · norm_num
          rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_filter,
            Finset.sum_const, hcard_ge, nsmul_eq_mul]
          field_simp [hM_ne]
      exact ⟨le_of_eq hsum, ⟨fun _ => trivial, fun _ => hsum⟩⟩
    evals := ev
    hevals_nonneg := fun i => by
      simp only [ev]; split_ifs <;> positivity
    hevals_sum := by
      have hsplit : ∀ i : Fin (M + 1),
          ev i = (if i.val < M then (1 : ℝ) / (2 * (M : ℝ)) else 0) +
                 (if 1 ≤ i.val then (1 : ℝ) / (2 * (M : ℝ)) else 0) := by
        intro i
        by_cases h0 : i.val = 0
        · have hlt : 0 < M := by omega
          simp only [ev, h0, hlt, show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, add_zero]
        · by_cases hMe : i.val = M
          · have hne0 : M ≠ 0 := by omega
            have h1M : 1 ≤ M := by omega
            have hnlt : ¬ (M < M) := lt_irrefl M
            simp only [ev, hMe, hne0, h1M, hnlt, ↓reduceIte, zero_add]
          · have hlt : i.val < M := by omega
            have hge : 1 ≤ i.val := by omega
            simp only [ev, hlt, hge, h0, hMe, ↓reduceIte]
            field_simp [hM_ne]; ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
        hcard_lt, hcard_ge, nsmul_eq_mul]
      field_simp [hM_ne]; ring
    hevals_sq := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two, hmix i, Complex.norm_real, Real.norm_eq_abs]
      have hev_nn : 0 ≤ ev i := by simp only [ev]; split_ifs <;> positivity
      rw [abs_of_nonneg hev_nn]
    hSlaterFlat := fun _ hsame => by
      exfalso
      have h01 := congrFun (hsame 0 1) ⟨0, by omega⟩
      simp only [rho, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        show (0 : ℕ) < M by omega, show ¬ (1 ≤ (0 : ℕ)) by omega] at h01
      have hne : (((1 : ℝ) / (M : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (div_pos one_pos hM_pos)
      exact hne h01 }

/-- **C12 (Interface Non-Vacuity Witnesses):**
Explicit, concrete, complete instances inhabiting every interface structure used in
`c08`, `c10`, and `c11`:
1. `TwoBodySpectralSystem` inhabited for EVERY `N ≥ 2` (covering `N = 2, 6, 7, 8, ...`).
2. `SmallNExteriorSystem` inhabited for EVERY `N ∈ {3, 4, 5, 6, 7}`.
3. `ThreeBodyTransferSystem` inhabited for EVERY `N ≥ 1000` (with strictly positive `Δ > 0`).
4. `FixedCutRigidityInterface k` inhabited for EVERY fixed cut `k ≥ 2`, with BOTH a zero-
   excitation (`m = 0`) state and a strictly positive excitation (`m > 0`) state at EVERY `N ≥ k`.
5. `MixedStateRDMSystem` inhabited for EVERY `M ≥ 1` in BOTH regimes:
   (a) pure Slater equality on `Fin 1 × Fin M × Fin M` (`∑ evals² = 1/M`, `S = log M`), and
   (b) strict mixed-state gap on `Fin 2 × Fin (M+1) × Fin (M+1)` (`∑ evals² < 1/M`, `S > log M`). -/
theorem c12_interface_nonvacuity_witnesses :
    (∀ N : ℕ, 2 ≤ N → Nonempty {S : TwoBodySpectralSystem // S.N = N}) ∧
    (∀ N : ℕ, N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 →
      Nonempty {S : SmallNExteriorSystem // S.N = N}) ∧
    (∀ N : ℕ, 1000 ≤ N → Nonempty {S : ThreeBodyTransferSystem // S.N = N}) ∧
    (∀ k : ℕ, 2 ≤ k →
      ∃ I : FixedCutRigidityInterface k,
        ∀ N : ℕ, k ≤ N →
          (∃ s0 : I.State N, I.excMean s0 = 0) ∧
          (∃ s1 : I.State N, 0 < I.excMean s1)) ∧
    (∀ M : ℕ, 1 ≤ M →
      (∃ S : MixedStateRDMSystem (Fin 1) (Fin M) (Fin M),
        S.M = M ∧
        (∑ s : Fin M, S.evals s ^ 2) = (1 : ℝ) / (M : ℝ) ∧
        shannonEntropy S.evals = Real.log (M : ℝ)) ∧
      (∃ S : MixedStateRDMSystem (Fin 2) (Fin (M + 1)) (Fin (M + 1)),
        S.M = M ∧
        (∑ s : Fin (M + 1), S.evals s ^ 2) < (1 : ℝ) / (M : ℝ) ∧
        Real.log (M : ℝ) < shannonEntropy S.evals)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N hN; exact ⟨⟨witnessTwoBody N hN, rfl⟩⟩
  · intro N _; exact ⟨⟨witnessSmallN N, rfl⟩⟩
  · intro N hN; exact ⟨⟨witnessThreeBody N hN, rfl⟩⟩
  · intro k hk
    refine ⟨witnessFixedCut k hk, fun N hNk => ?_⟩
    have hN0 : N ≠ 0 := by omega
    exact ⟨⟨false, rfl⟩, ⟨true, by simp [witnessFixedCut, hN0]⟩⟩
  · intro M hM
    have hc10 := c10_part2_local_stability_and_entropy_convexity.2.2.2.2.2.2
    constructor
    · refine ⟨witnessMixedSlater M hM, rfl, ?_, ?_⟩
      · have h := (hc10 (Fin 1) (Fin M) (Fin M) (witnessMixedSlater M hM)).2.2.1
        exact h.mpr ⟨fun _ => trivial, fun _ _ => rfl⟩
      · have h := (hc10 (Fin 1) (Fin M) (Fin M) (witnessMixedSlater M hM)).2.2.2
        exact h.mpr ⟨fun _ => trivial, fun _ _ => rfl⟩
    · refine ⟨witnessMixedGap M hM, rfl, ?_, ?_⟩
      · have h := hc10 (Fin 2) (Fin (M + 1)) (Fin (M + 1)) (witnessMixedGap M hM)
        refine lt_of_le_of_ne h.1 ?_
        intro heq
        have hsame := (h.2.2.1.mp heq).2
        have h01 := congrFun (hsame 0 1) ⟨0, by omega⟩
        simp only [witnessMixedGap, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
          show (0 : ℕ) < M by omega, show ¬ (1 ≤ (0 : ℕ)) by omega] at h01
        have hne : (((1 : ℝ) / (M : ℝ) : ℝ) : ℂ) ≠ 0 := by
          have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
          exact_mod_cast ne_of_gt (div_pos one_pos hM_pos)
        exact hne h01
      · have h := hc10 (Fin 2) (Fin (M + 1)) (Fin (M + 1)) (witnessMixedGap M hM)
        refine lt_of_le_of_ne h.2.1 ?_
        intro heq
        have hsame := (h.2.2.2.mp heq.symm).2
        have h01 := congrFun (hsame 0 1) ⟨0, by omega⟩
        simp only [witnessMixedGap, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
          show (0 : ℕ) < M by omega, show ¬ (1 ≤ (0 : ℕ)) by omega] at h01
        have hne : (((1 : ℝ) / (M : ℝ) : ℝ) : ℂ) ≠ 0 := by
          have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
          exact_mod_cast ne_of_gt (div_pos one_pos hM_pos)
        exact hne h01

end FermionicCLR
