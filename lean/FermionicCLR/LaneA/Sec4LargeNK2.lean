-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FermionicCLR.Core.CertAndBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Deficit Identity and `N ≥ 8` Two-Particle Stability (`c04`)

Proves `FermionicCLR.c04_deficit_identity_and_large_n_k2` (Section 4.5, Eqs. (K11)–(K12),
and Theorem 1.1 for `N ≥ 8`) unconditionally from Mathlib.
-/

@[expose] public section

open scoped BigOperators

namespace FermionicCLR

private theorem cN_eq_large {N : ℕ} (hN : 8 ≤ N) :
    cN N = ((17 : ℝ) * (N : ℝ) ^ 2 - 135 * (N : ℝ) + 51) / (84 * (N : ℝ) - 102) := by
  unfold cN
  match N, hN with
  | n + 8, _ => rfl

private theorem pointwise_cubic_bound {a b v : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hv0 : 0 ≤ v) (hva : v ≤ a) (hvb : v ≤ b) :
    (v - a * b) ^ 2 + v * ((a + b) / 2 - v) ≥
      (1 / 2 : ℝ) * v * (a * (1 - a) ^ 2 + b * (1 - b) ^ 2) := by
  have hord : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → v ≤ x →
      (v - x * y) ^ 2 + v * ((x + y) / 2 - v) ≥
        (1 / 2 : ℝ) * v * (x * (1 - x) ^ 2 + y * (1 - y) ^ 2) := by
    intro x y hx0 hxy hy1 hvx
    have hstep1 : x ^ 2 * y ^ 2 ≥ v * x * y ^ 2 := by
      have : 0 ≤ (x - v) * (x * y ^ 2) := by positivity
      linarith
    have hstep2 : 2 * (y - x) ^ 2 - (x ^ 3 + y ^ 3 - 2 * x * y ^ 2) ≥ 0 := by
      have hfac : x ^ 3 + y ^ 3 - 2 * x * y ^ 2 = (y - x) * (y ^ 2 - x * y - x ^ 2) := by ring
      have hle : y ^ 2 - x * y - x ^ 2 ≤ y - x := by
        nlinarith [sq_nonneg x]
      nlinarith
    have hid : 2 * ((v - x * y) ^ 2 + v * ((x + y) / 2 - v) -
        (1 / 2 : ℝ) * v * (x * (1 - x) ^ 2 + y * (1 - y) ^ 2)) =
        2 * (x ^ 2 * y ^ 2 - v * x * y ^ 2) +
          v * (2 * (y - x) ^ 2 - (x ^ 3 + y ^ 3 - 2 * x * y ^ 2)) := by ring
    nlinarith
  rcases le_total a b with hab | hba
  · exact hord a b ha0 hab hb1 hva
  · have h := hord b a hb0 hba ha1 hvb
    linarith

theorem c04_deficit_identity_and_large_n_k2 :
    (∀ (d N : ℕ) (x : Fin d → ℝ) (p : Fin d → Fin d → ℝ) (L P2 : ℝ),
      (∑ i, x i = (N : ℝ)) →
      (∀ i, ∑ j ∈ Finset.univ.erase i, p i j = ((N : ℝ) - 1) * x i) →
      (∀ i j, p i j = p j i) →
      L = 4 * P2 - 4 * (∑ i, ∑ j ∈ Finset.univ.erase i, p i j * x i * x j) +
          2 * (∑ i, ∑ j ∈ Finset.univ.erase i, x i ^ 2 * x j ^ 2) →
      4 * (((N : ℝ) * ((N : ℝ) - 1) / 2) - P2) =
        2 * ((N : ℝ) - 1) * ((N : ℝ) - ∑ i, x i ^ 2) - L +
        2 * ∑ i, ∑ j ∈ Finset.univ.erase i,
          ((p i j - x i * x j) ^ 2 + p i j * ((x i + x j) / 2 - p i j))) ∧
    (∀ a b v : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ v → v ≤ a → v ≤ b →
      (v - a * b) ^ 2 + v * ((a + b) / 2 - v) ≥
        (1 / 2 : ℝ) * v * (a * (1 - a) ^ 2 + b * (1 - b) ^ 2)) ∧
    (∀ (d N : ℕ) (x : Fin d → ℝ) (p : Fin d → Fin d → ℝ),
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      (∀ i j, i ≠ j → 0 ≤ p i j ∧ p i j ≤ x i ∧ p i j ≤ x j) →
      (∀ i, ∑ j ∈ Finset.univ.erase i, p i j = ((N : ℝ) - 1) * x i) →
      (∀ i j, p i j = p j i) →
      2 * ∑ i, ∑ j ∈ Finset.univ.erase i,
        ((p i j - x i * x j) ^ 2 + p i j * ((x i + x j) / 2 - p i j)) ≥
        2 * ((N : ℝ) - 1) * ∑ i, (x i * (1 - x i)) ^ 2) ∧
    (∀ (N : ℕ) (Δ L D2 R r z trG2 : ℝ),
      2 ≤ N → 0 < L → 0 < z → r = R / L →
      R ≤ z ^ 2 * trG2 →
      4 * D2 ≥ 2 * ((N : ℝ) - 1) * Δ - L + 2 * ((N : ℝ) - 1) * trG2 →
      4 * D2 ≥ 2 * ((N : ℝ) - 1) * Δ - L * (1 - 2 * ((N : ℝ) - 1) * r / z ^ 2)) ∧
    (∀ (N : ℕ) (Δ L D2 : ℝ),
      L ≤ ((N : ℝ) + 14) * Δ →
      4 * D2 ≥ 2 * ((N : ℝ) - 1) * Δ - L →
      4 * D2 ≥ ((N : ℝ) - 16) * Δ) ∧
    (∀ (N : ℕ) (Δ L D2 r q avgf : ℝ),
      8 ≤ N → 0 ≤ Δ → 0 ≤ L → 0 ≤ r →
      4 * r ≤ q →
      avgf ≤ 2 - 6 * r / (3 * (N : ℝ)) →
      q ≤ ((N : ℝ) / 2) / (2 * (3 / 10) * (1 - 3 / 10)) + avgf +
            4 / (1 - 3 / 10) * ((3 / 10) / ((N : ℝ) / 2) + (3 / 5) / (N : ℝ)) * r →
      L ≤ Δ * q →
      4 * D2 ≥ 2 * ((N : ℝ) - 1) * Δ - L →
      (1 - 17 / (14 * (N : ℝ))) * q ≤ 2 + 25 * (N : ℝ) / 21 ∧
      D2 ≥ cN N * Δ) ∧
    (cN 8 = 59 / 570 ∧
     (∀ N : ℕ, 8 ≤ N → 0 < cN N ∧ cN N < cN (N + 1)) ∧
     (∀ N : ℕ, 56 ≤ N → cN N < ((N : ℝ) - 16) / 4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d N x p L P2 hsumx hsump hsym hL
    have hexpand : ∀ i j : Fin d,
        (p i j - x i * x j) ^ 2 + p i j * ((x i + x j) / 2 - p i j) =
        x i ^ 2 * x j ^ 2 - 2 * p i j * x i * x j + (p i j * x i + p i j * x j) / 2 := by
      intro i j; ring
    have hpx_sym : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, p i j * x j) =
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, p i j * x i := by
      have h1 : ∀ f : Fin d → Fin d → ℝ,
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j) =
          ∑ i : Fin d, ∑ j : Fin d, if j ≠ i then f i j else 0 := by
        intro f
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
        have : (∑ j : Fin d, if j ≠ i then f i j else 0) =
            (∑ j : Fin d, f i j) - f i i := by
          rw [← Finset.sum_filter, Finset.filter_ne']
          exact Finset.sum_erase_eq_sub (Finset.mem_univ i)
        linarith
      rw [h1, h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, hsym j i]
    have hpx_val : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, p i j * x i) =
        ((N : ℝ) - 1) * ∑ i : Fin d, x i ^ 2 := by
      calc
        (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, p i j * x i)
            = ∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, p i j) * x i := by
              refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ i : Fin d, (((N : ℝ) - 1) * x i) * x i := by
              refine Finset.sum_congr rfl fun i _ => by rw [hsump i]
        _ = ((N : ℝ) - 1) * ∑ i : Fin d, x i ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
    have hhalf : ∀ f : Fin d → Fin d → ℝ,
        (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j / 2) =
        (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j) / 2 := by
      intro f
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    have hS : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        ((p i j - x i * x j) ^ 2 + p i j * ((x i + x j) / 2 - p i j)) =
        (∑ i, ∑ j ∈ Finset.univ.erase i, x i ^ 2 * x j ^ 2) -
        2 * (∑ i, ∑ j ∈ Finset.univ.erase i, p i j * x i * x j) +
        ((N : ℝ) - 1) * ∑ i, x i ^ 2 := by
      simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, add_div,
        Finset.sum_add_distrib]
      rw [hhalf (fun i j => p i j * x i), hhalf (fun i j => p i j * x j)]
      have h2 : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, 2 * p i j * x i * x j) =
          2 * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, p i j * x i * x j := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [h2, hpx_sym, hpx_val]
      ring
    rw [hS, hL]
    ring
  · intro a b v ha0 ha1 hb0 hb1 hv0 hva hvb
    exact pointwise_cubic_bound ha0 ha1 hb0 hb1 hv0 hva hvb
  · intro d N x p hx hp hsump hsym
    have hterm : ∀ i : Fin d, ∀ j ∈ Finset.univ.erase i,
        (p i j - x i * x j) ^ 2 + p i j * ((x i + x j) / 2 - p i j) ≥
        (1 / 2 : ℝ) * p i j * (x i * (1 - x i) ^ 2 + x j * (1 - x j) ^ 2) := by
      intro i j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      exact pointwise_cubic_bound (hx i).1 (hx i).2 (hx j).1 (hx j).2
        (hp i j hij).1 (hp i j hij).2.1 (hp i j hij).2.2
    have hsum1 : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        ((p i j - x i * x j) ^ 2 + p i j * ((x i + x j) / 2 - p i j)) ≥
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          (1 / 2 : ℝ) * p i j * (x i * (1 - x i) ^ 2 + x j * (1 - x j) ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hterm i j hj
    have hswap : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, p i j * (x j * (1 - x j) ^ 2)) =
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, p i j * (x i * (1 - x i) ^ 2) := by
      have h1 : ∀ f : Fin d → Fin d → ℝ,
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j) =
          ∑ i : Fin d, ∑ j : Fin d, if j ≠ i then f i j else 0 := by
        intro f
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
        have : (∑ j : Fin d, if j ≠ i then f i j else 0) =
            (∑ j : Fin d, f i j) - f i i := by
          rw [← Finset.sum_filter, Finset.filter_ne']
          exact Finset.sum_erase_eq_sub (Finset.mem_univ i)
        linarith
      rw [h1, h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, hsym j i]
    have heval : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        (1 / 2 : ℝ) * p i j * (x i * (1 - x i) ^ 2 + x j * (1 - x j) ^ 2)) =
        ((N : ℝ) - 1) * ∑ i : Fin d, (x i * (1 - x i)) ^ 2 := by
      have hsplit : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          (1 / 2 : ℝ) * p i j * (x i * (1 - x i) ^ 2 + x j * (1 - x j) ^ 2)) =
          (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, p i j * (x i * (1 - x i) ^ 2)) +
          (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, p i j * (x j * (1 - x j) ^ 2)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hsplit, hswap]
      have hcore : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, p i j * (x i * (1 - x i) ^ 2)) =
          ((N : ℝ) - 1) * ∑ i : Fin d, (x i * (1 - x i)) ^ 2 := by
        calc
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, p i j * (x i * (1 - x i) ^ 2))
              = ∑ i : Fin d, (∑ j ∈ Finset.univ.erase i, p i j) * (x i * (1 - x i) ^ 2) :=
                Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ i : Fin d, (((N : ℝ) - 1) * x i) * (x i * (1 - x i) ^ 2) :=
                Finset.sum_congr rfl fun i _ => by rw [hsump i]
          _ = ((N : ℝ) - 1) * ∑ i : Fin d, (x i * (1 - x i)) ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
      rw [hcore]; ring
    linarith
  · intro N Δ L D2 R r z trG2 hN hL hz hr hR hD2
    have hN1 : 0 ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hrew : L * (2 * ((N : ℝ) - 1) * r / z ^ 2) = 2 * ((N : ℝ) - 1) * (R / z ^ 2) := by
      rw [hr]; field_simp
    have htrG2 : R / z ^ 2 ≤ trG2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    nlinarith
  · intro N Δ L D2 hL hD2
    linarith
  · intro N Δ L D2 r q avgf hN hΔ hL hr h4r havgf hq hL_le hD2
    have hNr : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hq_r : q ≤ 25 * (N : ℝ) / 21 + 2 + 34 / (7 * (N : ℝ)) * r := by
      have h1 : ((N : ℝ) / 2) / (2 * (3 / 10) * (1 - 3 / 10)) = 25 * (N : ℝ) / 21 := by ring
      have h2 : 4 / (1 - 3 / 10) * ((3 / 10) / ((N : ℝ) / 2) + (3 / 5) / (N : ℝ)) * r -
          6 * r / (3 * (N : ℝ)) = 34 / (7 * (N : ℝ)) * r := by
        field_simp; ring
      linarith
    have h34_nn : 0 ≤ 34 / (7 * (N : ℝ)) := by positivity
    have hqr_bound : 34 / (7 * (N : ℝ)) * r ≤ 17 / (14 * (N : ℝ)) * q := by
      have h1 : 34 / (7 * (N : ℝ)) * r ≤ 34 / (7 * (N : ℝ)) * (q / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) h34_nn
      have h2 : 34 / (7 * (N : ℝ)) * (q / 4) = 17 / (14 * (N : ℝ)) * q := by
        field_simp; ring
      linarith
    have hmain : (1 - 17 / (14 * (N : ℝ))) * q ≤ 2 + 25 * (N : ℝ) / 21 := by linarith
    refine ⟨hmain, ?_⟩
    rw [cN_eq_large hN]
    have hfac_pos : 0 < 1 - 17 / (14 * (N : ℝ)) := by
      have : 17 / (14 * (N : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hq_ub : q ≤ (2 + 25 * (N : ℝ) / 21) / (1 - 17 / (14 * (N : ℝ))) :=
      (le_div_iff₀' hfac_pos).mpr hmain
    have hden_pos : (0 : ℝ) < 84 * (N : ℝ) - 102 := by linarith
    have halg : 2 * ((N : ℝ) - 1) - (2 + 25 * (N : ℝ) / 21) / (1 - 17 / (14 * (N : ℝ))) =
        4 * (((17 : ℝ) * (N : ℝ) ^ 2 - 135 * (N : ℝ) + 51) / (84 * (N : ℝ) - 102)) := by
      have hne1 : 1 - 17 / (14 * (N : ℝ)) ≠ 0 := hfac_pos.ne'
      have hne2 : (84 * (N : ℝ) - 102) ≠ 0 := hden_pos.ne'
      have hne3 : (N : ℝ) ≠ 0 := hN_pos.ne'
      have h1 : (2 + 25 * (N : ℝ) / 21) / (1 - 17 / (14 * (N : ℝ))) =
          (2 * (N : ℝ) * (42 + 25 * (N : ℝ))) / (3 * (14 * (N : ℝ) - 17)) := by
        have hne14 : 14 * (N : ℝ) - 17 ≠ 0 := by linarith
        rw [div_eq_div_iff hne1 (by positivity)]
        field_simp
        ring
      rw [h1]
      have hden14 : (0 : ℝ) < 14 * (N : ℝ) - 17 := by linarith
      have hmul : (6 * (14 * (N : ℝ) - 17)) ≠ 0 := by positivity
      apply mul_right_cancel₀ hmul
      have h84 : 84 * (N : ℝ) - 102 = 6 * (14 * (N : ℝ) - 17) := by ring
      rw [h84, sub_mul, mul_assoc (4 : ℝ), div_mul_cancel₀ _ hmul]
      have h3 : 2 * (N : ℝ) * (42 + 25 * (N : ℝ)) / (3 * (14 * (N : ℝ) - 17)) *
          (6 * (14 * (N : ℝ) - 17)) = 4 * (N : ℝ) * (42 + 25 * (N : ℝ)) := by
        have hne14 : 14 * (N : ℝ) - 17 ≠ 0 := hden14.ne'
        have hne3' : (3 * (14 * (N : ℝ) - 17)) ≠ 0 := by positivity
        rw [div_mul_eq_mul_div, div_eq_iff hne3']
        ring
      rw [h3]
      ring
    nlinarith
  · refine ⟨?_, ?_, ?_⟩
    · rw [cN_eq_large (le_refl 8)]
      norm_num
    · intro N hN
      have hNr : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN1 : 8 ≤ N + 1 := by omega
      rw [cN_eq_large hN, cN_eq_large hN1]
      have hd1 : (0 : ℝ) < 84 * (N : ℝ) - 102 := by linarith
      have hd2 : (0 : ℝ) < 84 * ((N + 1 : ℕ) : ℝ) - 102 := by push_cast; linarith
      constructor
      · refine div_pos ?_ hd1
        nlinarith
      · rw [div_lt_div_iff₀ hd1 hd2]
        push_cast
        nlinarith
    · intro N hN
      have hNr : (56 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [cN_eq_large (by omega : 8 ≤ N)]
      have hd : (0 : ℝ) < 84 * (N : ℝ) - 102 := by linarith
      rw [div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 4)]
      nlinarith

end FermionicCLR
