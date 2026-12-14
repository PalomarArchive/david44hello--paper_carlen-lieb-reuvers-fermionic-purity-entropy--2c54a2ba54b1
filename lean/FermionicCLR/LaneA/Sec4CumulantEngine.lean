-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FermionicCLR.Core.CertAndBounds
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost Function, Spectral Projection Absorption Engine, and Fivefold Cumulant Bound (`c03`)

Proves `FermionicCLR.c03_cost_function_and_cumulant_engine` (Sections 4.3–4.4, Theorem 1.2,
and Open Question 7.3) unconditionally from Mathlib.
-/

@[expose] public section

open scoped BigOperators

namespace FermionicCLR

private theorem affine_bound {a b x p q M : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (ha : p * a + q ≤ M) (hb : p * b + q ≤ M) : p * x + q ≤ M := by
  rcases le_or_gt 0 p with hp | hp <;> nlinarith

private theorem costF_le_corner {s w1 w2 w3 w4 : ℝ}
    (hs1 : 1 / 3 ≤ s) (hs2 : s ≤ 1)
    (h1 : w1 = 0 ∨ w1 = s) (h2 : w2 = 0 ∨ w2 = s)
    (h3 : w3 = 0 ∨ w3 = s) (h4 : w4 = 0 ∨ w4 = s) :
    costF w1 w2 w3 w4 ≤ s + s ^ 2 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;>
    (unfold costF; nlinarith)

private theorem costF_le_s_sq {s w1 w2 w3 w4 : ℝ}
    (hs1 : 1 / 3 ≤ s) (hs2 : s ≤ 1)
    (h1a : 0 ≤ w1) (h1b : w1 ≤ s) (h2a : 0 ≤ w2) (h2b : w2 ≤ s)
    (h3a : 0 ≤ w3) (h3b : w3 ≤ s) (h4a : 0 ≤ w4) (h4b : w4 ≤ s) :
    costF w1 w2 w3 w4 ≤ s + s ^ 2 := by
  have step1 : ∀ x1 x2 x3 x4 : ℝ,
      (x1 = 0 ∨ x1 = s) → (x2 = 0 ∨ x2 = s) → (x3 = 0 ∨ x3 = s) →
      0 ≤ x4 → x4 ≤ s → costF x1 x2 x3 x4 ≤ s + s ^ 2 := by
    intro x1 x2 x3 x4 hx1 hx2 hx3 h4l h4u
    have hlin : costF x1 x2 x3 x4 =
        (x3 + 1 / 2 - (x1 + x2)) * x4 +
          (x1 * x2 + (x1 + x2 + x3) / 2 - (x1 + x2) * x3) := by
      unfold costF; ring
    rw [hlin]
    refine affine_bound h4l h4u ?_ ?_
    · have h0 := costF_le_corner hs1 hs2 hx1 hx2 hx3 (Or.inl rfl)
      unfold costF at h0; linarith
    · have hs := costF_le_corner hs1 hs2 hx1 hx2 hx3 (Or.inr rfl)
      unfold costF at hs; linarith
  have step2 : ∀ x1 x2 x3 x4 : ℝ,
      (x1 = 0 ∨ x1 = s) → (x2 = 0 ∨ x2 = s) →
      0 ≤ x3 → x3 ≤ s → 0 ≤ x4 → x4 ≤ s → costF x1 x2 x3 x4 ≤ s + s ^ 2 := by
    intro x1 x2 x3 x4 hx1 hx2 h3l h3u h4l h4u
    have hlin : costF x1 x2 x3 x4 =
        (x4 + 1 / 2 - (x1 + x2)) * x3 +
          (x1 * x2 + (x1 + x2 + x4) / 2 - (x1 + x2) * x4) := by
      unfold costF; ring
    rw [hlin]
    refine affine_bound h3l h3u ?_ ?_
    · have h0 := step1 x1 x2 0 x4 hx1 hx2 (Or.inl rfl) h4l h4u
      unfold costF at h0; linarith
    · have hs := step1 x1 x2 s x4 hx1 hx2 (Or.inr rfl) h4l h4u
      unfold costF at hs; linarith
  have step3 : ∀ x1 x2 x3 x4 : ℝ,
      (x1 = 0 ∨ x1 = s) →
      0 ≤ x2 → x2 ≤ s → 0 ≤ x3 → x3 ≤ s → 0 ≤ x4 → x4 ≤ s →
      costF x1 x2 x3 x4 ≤ s + s ^ 2 := by
    intro x1 x2 x3 x4 hx1 h2l h2u h3l h3u h4l h4u
    have hlin : costF x1 x2 x3 x4 =
        (x1 + 1 / 2 - (x3 + x4)) * x2 +
          (x3 * x4 + (x1 + x3 + x4) / 2 - x1 * (x3 + x4)) := by
      unfold costF; ring
    rw [hlin]
    refine affine_bound h2l h2u ?_ ?_
    · have h0 := step2 x1 0 x3 x4 hx1 (Or.inl rfl) h3l h3u h4l h4u
      unfold costF at h0; linarith
    · have hs := step2 x1 s x3 x4 hx1 (Or.inr rfl) h3l h3u h4l h4u
      unfold costF at hs; linarith
  have hlin : costF w1 w2 w3 w4 =
      (w2 + 1 / 2 - (w3 + w4)) * w1 +
        (w3 * w4 + (w2 + w3 + w4) / 2 - w2 * (w3 + w4)) := by
    unfold costF; ring
  rw [hlin]
  refine affine_bound h1a h1b ?_ ?_
  · have h0 := step3 0 w2 w3 w4 (Or.inl rfl) h2a h2b h3a h3b h4a h4b
    unfold costF at h0; linarith
  · have hs := step3 s w2 w3 w4 (Or.inr rfl) h2a h2b h3a h3b h4a h4b
    unfold costF at hs; linarith

private theorem hermitian_trace_xyxy {d : ℕ} (X Y : Fin d → Fin d → ℂ)
    (hX : ∀ i j, X i j = starRingEnd ℂ (X j i))
    (hY : ∀ i j, Y i j = starRingEnd ℂ (Y j i)) :
    ‖∑ a, ∑ b, ∑ c, ∑ e, X a b * Y b c * X c e * Y e a‖ ≤
      (∑ a, ∑ b, ∑ c, ∑ e, X a b * X b c * Y c e * Y e a).re := by
  let M : Fin d → Fin d → ℂ := fun a c => ∑ b, X a b * Y b c
  have hLHS : (∑ a, ∑ b, ∑ c, ∑ e, X a b * Y b c * X c e * Y e a) =
      ∑ a, ∑ c, M a c * M c a := by
    calc
      (∑ a, ∑ b, ∑ c, ∑ e, X a b * Y b c * X c e * Y e a)
          = ∑ a, ∑ c, ∑ b, ∑ e, (X a b * Y b c) * (X c e * Y e a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            refine Finset.sum_congr rfl fun b _ => ?_
            refine Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ a, ∑ c, M a c * M c a := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
            simp only [M, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
  have hRHS : (∑ a, ∑ b, ∑ c, ∑ e, X a b * X b c * Y c e * Y e a) =
      ∑ a, ∑ c, starRingEnd ℂ (M a c) * M a c := by
    have h1 : ∀ a c : Fin d, starRingEnd ℂ (M a c) * M a c =
        ∑ b, ∑ e, X b a * X a e * Y e c * Y c b := by
      intro a c
      simp only [M, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
      rw [← hX b a, ← hY c b]
      ring
    simp_rw [h1]
    calc
      (∑ a, ∑ b, ∑ c, ∑ e, X a b * X b c * Y c e * Y e a)
          = ∑ b, ∑ a, ∑ c, ∑ e, X a b * X b c * Y c e * Y e a := Finset.sum_comm
      _ = ∑ b, ∑ e, ∑ a, ∑ c, X a b * X b c * Y c e * Y e a := by
            refine Finset.sum_congr rfl fun b _ => ?_
            calc
              (∑ a, ∑ c, ∑ e, X a b * X b c * Y c e * Y e a)
                  = ∑ a, ∑ e, ∑ c, X a b * X b c * Y c e * Y e a :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ e, ∑ a, ∑ c, X a b * X b c * Y c e * Y e a := Finset.sum_comm
      _ = ∑ a, ∑ c, ∑ b, ∑ e, X b a * X a e * Y e c * Y c b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => rfl
  have hRHS_re : (∑ a, ∑ b, ∑ c, ∑ e, X a b * X b c * Y c e * Y e a).re =
      ∑ a, ∑ c, ‖M a c‖ ^ 2 := by
    rw [hRHS]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    have hconj : (starRingEnd ℂ (M a c) * M a c).re = ‖M a c‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact hconj
  rw [hLHS, hRHS_re]
  calc
    ‖∑ a, ∑ c, M a c * M c a‖
        ≤ ∑ a, ‖∑ c, M a c * M c a‖ := norm_sum_le _ _
    _ ≤ ∑ a, ∑ c, ‖M a c * M c a‖ := Finset.sum_le_sum fun a _ => norm_sum_le _ _
    _ ≤ ∑ a, ∑ c, (‖M a c‖ ^ 2 + ‖M c a‖ ^ 2) / 2 := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => ?_
          rw [norm_mul]
          nlinarith [sq_nonneg (‖M a c‖ - ‖M c a‖)]
    _ = (∑ a, ∑ c, ‖M a c‖ ^ 2) / 2 + (∑ a, ∑ c, ‖M c a‖ ^ 2) / 2 := by
          simp_rw [add_div, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
    _ = ∑ a, ∑ c, ‖M a c‖ ^ 2 := by
          have hswap : (∑ a : Fin d, ∑ c : Fin d, ‖M c a‖ ^ 2) =
              ∑ a : Fin d, ∑ c : Fin d, ‖M a c‖ ^ 2 := Finset.sum_comm
          rw [hswap]; ring

theorem c03_cost_function_and_cumulant_engine :
    (∀ w1 w2 w3 w4 : ℝ,
      2 * costF w1 w2 w3 w4 =
        w1 * (1 - w1) + w2 * (1 - w2) + w3 * (1 - w3) + w4 * (1 - w4) +
        (w1 + w2 - w3 - w4) ^ 2) ∧
    (∀ w1 w2 w3 w4 : ℝ,
      0 ≤ w1 → w1 ≤ 1 → 0 ≤ w2 → w2 ≤ 1 → 0 ≤ w3 → w3 ≤ 1 → 0 ≤ w4 → w4 ≤ 1 →
      2 * costF w1 w2 w3 w4 ≤
        4 - 3 * (w1 * (1 - w1) + w2 * (1 - w2) + w3 * (1 - w3) + w4 * (1 - w4))) ∧
    (∀ s w1 w2 w3 w4 : ℝ,
      1 / 3 ≤ s → s ≤ 1 →
      0 ≤ w1 → w1 ≤ s → 0 ≤ w2 → w2 ≤ s → 0 ≤ w3 → w3 ≤ s → 0 ≤ w4 → w4 ≤ s →
      costF w1 w2 w3 w4 ≤ s + s ^ 2) ∧
    (∀ (d : ℕ) (x : Fin d → ℝ) (W : Fin d → Fin d → Fin d → Fin d → ℝ) (L R z : ℝ),
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      (∀ k l m n, 0 ≤ W k l m n) →
      0 < L → 0 < z →
      (∑ k, ∑ l, ∑ m, ∑ n, W k l m n = L) →
      (4 * R / z ≤ ∑ k, ∑ l, ∑ m, ∑ n,
        W k l m n * (x k * (1 - x k) + x l * (1 - x l) + x m * (1 - x m) + x n * (1 - x n))) →
      (∑ k, ∑ l, ∑ m, ∑ n, W k l m n * costF (x k) (x l) (x m) (x n)) / L ≤
        2 - 6 * (R / L) / z) ∧
    (∀ (d : ℕ) (X Y : Fin d → Fin d → ℂ),
      (∀ i j, X i j = starRingEnd ℂ (X j i)) →
      (∀ i j, Y i j = starRingEnd ℂ (Y j i)) →
      ‖∑ a, ∑ b, ∑ c, ∑ e, X a b * Y b c * X c e * Y e a‖ ≤
        (∑ a, ∑ b, ∑ c, ∑ e, X a b * X b c * Y c e * Y e a).re) ∧
    (∀ lam y : ℝ, 0 < lam → lam ≤ 1 → 0 ≤ y → y ≤ 1 →
      (1 - lam * y) ^ 2 ≤ 1 - lam * (2 - lam) * y) ∧
    (∀ (L Δ R Q Tp L0 cplus c3 t3 avgf κ h u lam : ℝ),
      0 < L → 0 ≤ Δ → 0 ≤ R → 0 ≤ Q → 0 ≤ Tp → 0 ≤ L0 → 0 ≤ cplus →
      0 < κ → 0 < h → 0 < u → u < 1 → 0 < lam → lam ≤ 1 →
      L ^ 2 ≤ Δ * Q → 4 * R ≤ Q → Q = avgf * L + c3 + 4 * t3 →
      c3 ≤ cplus → t3 ≤ Tp →
      L0 ≤ L - lam * (2 - lam) / h * cplus →
      Tp ≤ Real.sqrt (L0 * (κ * Tp + R) / 2) + lam * R / h →
      lam * (2 - lam) * κ ≥ 2 * u * (1 - u) * h →
      4 * (R / L) ≤ Q / L ∧
      Q / L ≤ κ / (2 * u * (1 - u)) + avgf + 4 / (1 - u) * (u / κ + lam / h) * (R / L) ∧
      L ≤ Δ * (Q / L)) ∧
    (∀ (N : ℕ) (Δ L r q avgf : ℝ),
      2 ≤ N → 0 ≤ Δ → 0 ≤ L → 0 ≤ r →
      r ≤ 3 * (N : ℝ) / 4 →
      avgf ≤ 2 - 6 * r / (3 * (N : ℝ)) →
      q ≤ ((N : ℝ) / 2) / (2 * (1 / 2) * (1 - 1 / 2)) + avgf +
            4 / (1 - 1 / 2) * ((1 / 2) / ((N : ℝ) / 2) + 1 / (N : ℝ)) * r →
      L ≤ Δ * q →
      L ≤ ((N : ℝ) + 25 / 2) * Δ ∧ L ≤ ((N : ℝ) + 14) * Δ) ∧
    (∀ (N : ℕ) (F1 : ℝ), 4 ≤ N → 0 < F1 →
      (N : ℝ) + 14 < 5 * (N : ℝ) ∧
      ((N : ℝ) + 14) * F1 / 16 < 5 * (N : ℝ) * F1 / 16) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w1 w2 w3 w4
    unfold costF; ring
  · intro w1 w2 w3 w4 _ _ _ _ _ _ _ _
    unfold costF
    have hsq : 0 ≤ (w1 - w2) ^ 2 + (w1 + w3 - 1) ^ 2 + (w1 + w4 - 1) ^ 2 +
        (w2 + w3 - 1) ^ 2 + (w2 + w4 - 1) ^ 2 + (w3 - w4) ^ 2 := by positivity
    linarith
  · intro s w1 w2 w3 w4 hs1 hs2 h1a h1b h2a h2b h3a h3b h4a h4b
    exact costF_le_s_sq hs1 hs2 h1a h1b h2a h2b h3a h3b h4a h4b
  · intro d x W L R z _ hW hL hz hsum hR
    have hpt : ∀ k l m n,
        2 * (W k l m n * costF (x k) (x l) (x m) (x n)) ≤
        W k l m n * (4 - 3 * (x k * (1 - x k) + x l * (1 - x l) +
          x m * (1 - x m) + x n * (1 - x n))) := by
      intro k l m n
      have hcf : 2 * costF (x k) (x l) (x m) (x n) ≤
          4 - 3 * (x k * (1 - x k) + x l * (1 - x l) +
            x m * (1 - x m) + x n * (1 - x n)) := by
        unfold costF
        have hsq : 0 ≤ (x k - x l) ^ 2 + (x k + x m - 1) ^ 2 + (x k + x n - 1) ^ 2 +
            (x l + x m - 1) ^ 2 + (x l + x n - 1) ^ 2 + (x m - x n) ^ 2 := by positivity
        linarith
      nlinarith [hW k l m n]
    have hsum_le :
        2 * (∑ k, ∑ l, ∑ m, ∑ n, W k l m n * costF (x k) (x l) (x m) (x n)) ≤
        4 * (∑ k, ∑ l, ∑ m, ∑ n, W k l m n) -
        3 * (∑ k, ∑ l, ∑ m, ∑ n, W k l m n *
          (x k * (1 - x k) + x l * (1 - x l) + x m * (1 - x m) + x n * (1 - x n))) := by
      have h1 : (∑ k, ∑ l, ∑ m, ∑ n, 2 * (W k l m n * costF (x k) (x l) (x m) (x n))) ≤
          ∑ k, ∑ l, ∑ m, ∑ n, W k l m n *
            (4 - 3 * (x k * (1 - x k) + x l * (1 - x l) + x m * (1 - x m) + x n * (1 - x n))) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => hpt k l m n
      have h2 : (∑ k, ∑ l, ∑ m, ∑ n, 2 * (W k l m n * costF (x k) (x l) (x m) (x n))) =
          2 * (∑ k, ∑ l, ∑ m, ∑ n, W k l m n * costF (x k) (x l) (x m) (x n)) := by
        symm
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
      have h3 : (∑ k, ∑ l, ∑ m, ∑ n, W k l m n *
            (4 - 3 * (x k * (1 - x k) + x l * (1 - x l) + x m * (1 - x m) + x n * (1 - x n)))) =
          4 * (∑ k, ∑ l, ∑ m, ∑ n, W k l m n) -
          3 * (∑ k, ∑ l, ∑ m, ∑ n, W k l m n *
            (x k * (1 - x k) + x l * (1 - x l) + x m * (1 - x m) + x n * (1 - x n))) := by
        have hsub : ∀ k l m n,
            W k l m n * (4 - 3 * (x k * (1 - x k) + x l * (1 - x l) +
              x m * (1 - x m) + x n * (1 - x n))) =
            4 * W k l m n - 3 * (W k l m n * (x k * (1 - x k) + x l * (1 - x l) +
              x m * (1 - x m) + x n * (1 - x n))) := fun k l m n => by ring
        have hsplit : (∑ k, ∑ l, ∑ m, ∑ n, W k l m n *
              (4 - 3 * (x k * (1 - x k) + x l * (1 - x l) + x m * (1 - x m) + x n * (1 - x n)))) =
            (∑ k, ∑ l, ∑ m, ∑ n, 4 * W k l m n) -
            (∑ k, ∑ l, ∑ m, ∑ n, 3 * (W k l m n * (x k * (1 - x k) + x l * (1 - x l) +
              x m * (1 - x m) + x n * (1 - x n)))) := by
          simp_rw [hsub, Finset.sum_sub_distrib]
        rw [hsplit]
        congr 1 <;>
          (symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_;
           rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_;
           rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_;
           rw [Finset.mul_sum])
      linarith
    rw [hsum] at hsum_le
    have h4 : 2 * (∑ k, ∑ l, ∑ m, ∑ n, W k l m n * costF (x k) (x l) (x m) (x n)) ≤
        4 * L - 12 * R / z := by
      have h12 : 3 * (4 * R / z) = 12 * R / z := by ring
      linarith
    have h5 : (∑ k, ∑ l, ∑ m, ∑ n, W k l m n * costF (x k) (x l) (x m) (x n)) ≤
        (2 - 6 * (R / L) / z) * L := by
      have hEq : (2 - 6 * (R / L) / z) * L = 2 * L - 6 * R / z := by
        field_simp
      have h6 : 2 * (2 * L - 6 * R / z) = 4 * L - 12 * R / z := by ring
      linarith
    exact (div_le_iff₀ hL).mpr h5
  · intro d X Y hX hY
    exact hermitian_trace_xyxy X Y hX hY
  · intro lam y hlam1 hlam2 hy1 hy2
    have hid : 1 - lam * (2 - lam) * y - (1 - lam * y) ^ 2 = lam ^ 2 * y * (1 - y) := by ring
    have hnn : 0 ≤ lam ^ 2 * y * (1 - y) := by
      have h1my : 0 ≤ 1 - y := by linarith
      positivity
    linarith
  · intro L Δ R Q Tp L0 cplus c3 t3 avgf κ h u lam
      hL hΔ hR hQ hTp hL0 hcplus hκ hh hu1 hu2 hlam1 hlam2
      hL2 h4R hQeq hc3 ht3 hL0_le hTp_le habs
    have h1mu : 0 < 1 - u := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have : 4 * (R / L) = (4 * R) / L := by ring
      rw [this]
      exact div_le_div_of_nonneg_right h4R hL.le
    · have hprod_nonneg : 0 ≤ L0 * (κ * Tp + R) / 2 := by positivity
      have hamgm : Real.sqrt (L0 * (κ * Tp + R) / 2) ≤
          κ * L0 / (8 * u) + u * (Tp + R / κ) := by
        have hrhs_nn : 0 ≤ κ * L0 / (8 * u) + u * (Tp + R / κ) := by positivity
        have hsq : L0 * (κ * Tp + R) / 2 ≤ (κ * L0 / (8 * u) + u * (Tp + R / κ)) ^ 2 := by
          have hdiff : (κ * L0 / (8 * u) + u * (Tp + R / κ)) ^ 2 - L0 * (κ * Tp + R) / 2 =
              (κ * L0 / (8 * u) - u * (Tp + R / κ)) ^ 2 := by
            field_simp; ring
          nlinarith [sq_nonneg (κ * L0 / (8 * u) - u * (Tp + R / κ))]
        calc
          Real.sqrt (L0 * (κ * Tp + R) / 2)
              ≤ Real.sqrt ((κ * L0 / (8 * u) + u * (Tp + R / κ)) ^ 2) :=
                Real.sqrt_le_sqrt hsq
          _ = κ * L0 / (8 * u) + u * (Tp + R / κ) := Real.sqrt_sq hrhs_nn
      have hTp1 : (1 - u) * Tp ≤ κ * L0 / (8 * u) + (u / κ + lam / h) * R := by
        have hlin : Tp ≤ κ * L0 / (8 * u) + u * (Tp + R / κ) + lam * R / h := by linarith
        have hrew : u * (Tp + R / κ) + lam * R / h = u * Tp + (u / κ + lam / h) * R := by ring
        linarith
      have h4Tp : 4 * Tp ≤ κ / (2 * u * (1 - u)) * L0 + 4 / (1 - u) * (u / κ + lam / h) * R := by
        have hdiv : Tp ≤ (κ * L0 / (8 * u) + (u / κ + lam / h) * R) / (1 - u) :=
          (le_div_iff₀ h1mu).mpr (by linarith)
        have hrew : 4 * ((κ * L0 / (8 * u) + (u / κ + lam / h) * R) / (1 - u)) =
            κ / (2 * u * (1 - u)) * L0 + 4 / (1 - u) * (u / κ + lam / h) * R := by
          field_simp; ring
        linarith
      have hcoeff_ge : 1 ≤ κ / (2 * u * (1 - u)) * (lam * (2 - lam) / h) := by
        have hden : 0 < 2 * u * (1 - u) * h := by positivity
        have hEq : κ / (2 * u * (1 - u)) * (lam * (2 - lam) / h) =
            (lam * (2 - lam) * κ) / (2 * u * (1 - u) * h) := by
          field_simp
        rw [hEq, one_le_div hden]
        exact habs
      have hK_nn : 0 ≤ κ / (2 * u * (1 - u)) := by positivity
      have hKL0 : κ / (2 * u * (1 - u)) * L0 ≤ κ / (2 * u * (1 - u)) * L - cplus := by
        have h1 : κ / (2 * u * (1 - u)) * L0 ≤
            κ / (2 * u * (1 - u)) * (L - lam * (2 - lam) / h * cplus) :=
          mul_le_mul_of_nonneg_left hL0_le hK_nn
        have h2 : κ / (2 * u * (1 - u)) * (L - lam * (2 - lam) / h * cplus) =
            κ / (2 * u * (1 - u)) * L -
              (κ / (2 * u * (1 - u)) * (lam * (2 - lam) / h)) * cplus := by ring
        nlinarith
      have hQle : Q ≤ (κ / (2 * u * (1 - u)) + avgf) * L +
          4 / (1 - u) * (u / κ + lam / h) * R := by linarith
      have hQdiv : Q / L ≤
          ((κ / (2 * u * (1 - u)) + avgf) * L + 4 / (1 - u) * (u / κ + lam / h) * R) / L :=
        div_le_div_of_nonneg_right hQle hL.le
      have hEq : ((κ / (2 * u * (1 - u)) + avgf) * L + 4 / (1 - u) * (u / κ + lam / h) * R) / L =
          κ / (2 * u * (1 - u)) + avgf + 4 / (1 - u) * (u / κ + lam / h) * (R / L) := by
        field_simp
      linarith
    · have hEq : Δ * (Q / L) = (Δ * Q) / L := by ring
      rw [hEq, le_div_iff₀ hL]
      nlinarith
  · intro N Δ L r q avgf hN hΔ hL hr hr_le havgf hq hL_le
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hq_simp : q ≤ (N : ℝ) + 2 + 14 / (N : ℝ) * r := by
      have h1 : ((N : ℝ) / 2) / (2 * (1 / 2) * (1 - 1 / 2)) = (N : ℝ) := by ring
      have h2 : 4 / (1 - 1 / 2) * ((1 / 2) / ((N : ℝ) / 2) + 1 / (N : ℝ)) * r -
          6 * r / (3 * (N : ℝ)) = 14 / (N : ℝ) * r := by
        field_simp; ring
      linarith
    have hr_term : 14 / (N : ℝ) * r ≤ 21 / 2 := by
      have h1 : 14 / (N : ℝ) * r ≤ 14 / (N : ℝ) * (3 * (N : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hr_le (by positivity)
      have h2 : 14 / (N : ℝ) * (3 * (N : ℝ) / 4) = 21 / 2 := by
        field_simp; ring
      linarith
    have hq_le : q ≤ (N : ℝ) + 25 / 2 := by linarith
    constructor
    · nlinarith
    · nlinarith
  · intro N F1 hN hF1
    have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    constructor <;> nlinarith

end FermionicCLR
