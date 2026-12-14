-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FermionicCLR.Core.CertAndBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace FermionicCLR

private theorem central_binom_div_four_pow_le_half (j : ℕ) (hj : 1 ≤ j) :
    (Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j ≤ 1 / 2 := by
  induction j with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp; norm_num
    | succ n =>
      have ihm := ih (by omega)
      have hch_nat : Nat.choose (2 * (n + 2)) (n + 2) * (n + 2) =
          2 * (2 * (n + 1) + 1) * Nat.choose (2 * (n + 1)) (n + 1) := by
        have h1 : (n + 2) * Nat.choose (2 * n + 4) (n + 2) =
            (2 * n + 4) * Nat.choose (2 * n + 3) (n + 1) := by
          have ha := Nat.add_one_mul_choose_eq (2 * n + 3) (n + 1)
          linarith
        have h2 : (n + 2) * Nat.choose (2 * n + 3) (n + 1) =
            (2 * n + 3) * Nat.choose (2 * n + 2) (n + 1) := by
          have hsub : 2 * n + 3 - (n + 1) = n + 2 := by omega
          have hsym1 : Nat.choose (2 * n + 3) (n + 1) = Nat.choose (2 * n + 3) (n + 2) := by
            rw [← hsub]; exact (Nat.choose_symm (by omega)).symm
          have ha := Nat.add_one_mul_choose_eq (2 * n + 2) (n + 1)
          rw [hsym1]
          linarith
        have h2a : 2 * (n + 2) = 2 * n + 4 := by omega
        have h2b : 2 * (n + 1) = 2 * n + 2 := by omega
        have h2c : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
        rw [h2c, h2a, h2b]
        have hmul : (n + 2) * ((n + 2) * Nat.choose (2 * n + 4) (n + 2)) =
            (n + 2) * (2 * (2 * n + 3) * Nat.choose (2 * n + 2) (n + 1)) := by
          calc (n + 2) * ((n + 2) * Nat.choose (2 * n + 4) (n + 2))
              = (n + 2) * ((2 * n + 4) * Nat.choose (2 * n + 3) (n + 1)) := by rw [h1]
            _ = (2 * n + 4) * ((n + 2) * Nat.choose (2 * n + 3) (n + 1)) := by ring
            _ = (2 * n + 4) * ((2 * n + 3) * Nat.choose (2 * n + 2) (n + 1)) := by rw [h2]
            _ = (n + 2) * (2 * (2 * n + 3) * Nat.choose (2 * n + 2) (n + 1)) := by ring
        have hcan := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n + 2) hmul
        linarith
      have hchR : (Nat.choose (2 * (n + 2)) (n + 2) : ℝ) * ((n + 2 : ℕ) : ℝ) =
          (2 * (2 * (n + 1) + 1 : ℕ) : ℝ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) := by
        exact_mod_cast hch_nat
      have hstep : (Nat.choose (2 * (n + 2)) (n + 2) : ℝ) / (4 : ℝ) ^ (n + 2) =
          (((2 * (n + 1) + 1 : ℕ) : ℝ) / (2 * ((n + 2 : ℕ) : ℝ))) *
            ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1)) := by
        have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have h4ne : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
        rw [pow_succ]
        field_simp [hn2, h4ne]
        linarith
      rw [hstep]
      have hrat : ((2 * (n + 1) + 1 : ℕ) : ℝ) / (2 * ((n + 2 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        push_cast; linarith
      have hnn : 0 ≤ (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1) := by positivity
      calc (((2 * (n + 1) + 1 : ℕ) : ℝ) / (2 * ((n + 2 : ℕ) : ℝ))) *
            ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1))
          ≤ 1 * ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_right hrat hnn
        _ ≤ 1 / 2 := by linarith

/-- **C09 (Sections 6.1–6.3, Lemmas 6.1, 6.2, and 6.4 — Field Commutator Exponent,
Adaptive Branching Algebra, and Complete Wick Polynomial Simplex Rigidity):**
1. Lemma 6.1 commutator exponent: for `r, s ≥ 1` and `1 ≤ b ≤ min(2r, 2s)`,
   `⌊(2r - b)/2⌋ + ⌊(2s - b)/2⌋ ≤ r + s - 2`.
2. Lemma 6.2 adaptive branching algebra: `k_± = 1 ± η x - (1/2) η² x²` obeys
   `(1/2)(k_+² + k_-²) = 1 + (1/4) η⁴ x⁴`, and the stopping-time drift bound
   `(1/2) c δ⁶ E ≤ M` with `ℓ_* ≥ δ⁻⁷` gives `E / ℓ_* ≤ (2M/c) δ`.
3. **Lemma 6.4 (Eq. (F4)) Complete Wick Purity Polynomial Rigidity for ALL `k ≥ 2`:**
   on the CAR simplex `t ≥ 0, b ≥ 0, t + b ≤ 1`:
   - `wickPoly k t b ≤ (1/2)(t^k + (t + b)^k) ≤ (t + b)^k ≤ 1`;
   - quantitative rigidity gap: `1 - wickPoly k t b ≥ (1/2)(1 - t)` and
     `1 - wickPoly k t b ≥ (1/2) b`;
   - unique maximizer: `wickPoly k t b = 1 ↔ t = 1 ∧ b = 0`.
4. Explicit `k = 4` formula (Figure 3(b)): `wickPoly 4 t b = t⁴ + 3 t² b² + (3/8) b⁴`
   and `wickPoly 4 0 1 = 3/8 < 1`. -/
theorem c09_part2_branching_and_wick_rigidity :
    (∀ r s b : ℕ, 1 ≤ r → 1 ≤ s → 1 ≤ b → b ≤ 2 * r → b ≤ 2 * s →
      (2 * r - b) / 2 + (2 * s - b) / 2 ≤ r + s - 2) ∧
    (∀ η x : ℝ,
      let kp := 1 + η * x - (1 / 2 : ℝ) * η ^ 2 * x ^ 2
      let km := 1 - η * x - (1 / 2 : ℝ) * η ^ 2 * x ^ 2
      (1 / 2 : ℝ) * (kp ^ 2 + km ^ 2) = 1 + (1 / 4 : ℝ) * η ^ 4 * x ^ 4) ∧
    (∀ c δ E M ell : ℝ, 0 < c → 0 < δ → 0 ≤ E → 0 ≤ M →
      (1 / 2 : ℝ) * c * δ ^ 6 * E ≤ M →
      δ ^ (-(7 : ℤ)) ≤ ell →
      E / ell ≤ (2 * M / c) * δ) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ t b : ℝ, 0 ≤ t → 0 ≤ b → t + b ≤ 1 →
      wickPoly k t b ≤ (1 / 2 : ℝ) * (t ^ k + (t + b) ^ k) ∧
      wickPoly k t b ≤ (t + b) ^ k ∧
      wickPoly k t b ≤ 1 ∧
      (1 / 2 : ℝ) * (1 - t) ≤ 1 - wickPoly k t b ∧
      (1 / 2 : ℝ) * b ≤ 1 - wickPoly k t b ∧
      (wickPoly k t b = 1 ↔ t = 1 ∧ b = 0)) ∧
    (∀ t b : ℝ, wickPoly 4 t b = t ^ 4 + 3 * t ^ 2 * b ^ 2 + (3 / 8 : ℝ) * b ^ 4) ∧
    (wickPoly 4 0 1 = 3 / 8 ∧ wickPoly 4 0 1 < 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r s b hr hs hb hbr hbs
    omega
  · intro η x; dsimp only; ring
  · intro c δ E M ell hc hδ hE hM hdrift hell
    have hδ7_pos : 0 < δ ^ (7 : ℕ) := by positivity
    have hinv : δ ^ (-(7 : ℤ)) = (δ ^ (7 : ℕ))⁻¹ := by
      rw [show (-(7 : ℤ)) = -(7 : ℕ) by rfl, zpow_neg, zpow_natCast]
    rw [hinv] at hell
    have hell_pos : 0 < ell := lt_of_lt_of_le (inv_pos.mpr hδ7_pos) hell
    have hE_le : E ≤ (2 * M / c) / δ ^ 6 := by
      rw [le_div_iff₀ (by positivity : 0 < δ ^ 6)]
      have hc_ne : c ≠ 0 := ne_of_gt hc
      have h1 : (2 * M / c) * c = 2 * M := div_mul_cancel₀ _ hc_ne
      nlinarith
    have h1 : E / ell ≤ E * δ ^ 7 := by
      rw [div_le_iff₀ hell_pos]
      have h2 : 1 ≤ ell * δ ^ 7 := by
        have := mul_le_mul_of_nonneg_right hell (le_of_lt hδ7_pos)
        rwa [inv_mul_cancel₀ (ne_of_gt hδ7_pos)] at this
      nlinarith
    have h2 : E * δ ^ 7 ≤ (2 * M / c) * δ := by
      have hδ6_ne : δ ^ 6 ≠ 0 := by positivity
      calc E * δ ^ 7 ≤ ((2 * M / c) / δ ^ 6) * δ ^ 7 :=
            mul_le_mul_of_nonneg_right hE_le (le_of_lt hδ7_pos)
        _ = (2 * M / c) * δ := by field_simp [hδ6_ne]
    linarith
  · intro k hk t b ht hb htb
    have hwick_half : wickPoly k t b ≤ (1 / 2 : ℝ) * (t ^ k + (t + b) ^ k) := by
      unfold wickPoly
      rw [Finset.sum_range_succ']
      simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, div_one, mul_one,
        Nat.sub_zero, one_mul]
      have htail :
          ∑ j ∈ Finset.range (k / 2),
            (Nat.choose k (2 * (j + 1)) : ℝ) *
              ((Nat.choose (2 * (j + 1)) (j + 1) : ℝ) / (4 : ℝ) ^ (j + 1)) *
              t ^ (k - 2 * (j + 1)) * b ^ (2 * (j + 1)) ≤
          (1 / 2 : ℝ) * ((t + b) ^ k - t ^ k) := by
        have hstep1 :
            ∑ j ∈ Finset.range (k / 2),
              (Nat.choose k (2 * (j + 1)) : ℝ) *
                ((Nat.choose (2 * (j + 1)) (j + 1) : ℝ) / (4 : ℝ) ^ (j + 1)) *
                t ^ (k - 2 * (j + 1)) * b ^ (2 * (j + 1)) ≤
            ∑ j ∈ Finset.range (k / 2),
              (1 / 2 : ℝ) * ((Nat.choose k (2 * (j + 1)) : ℝ) *
                t ^ (k - 2 * (j + 1)) * b ^ (2 * (j + 1))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hc := central_binom_div_four_pow_le_half (j + 1) (by omega)
          have hnn : 0 ≤ (Nat.choose k (2 * (j + 1)) : ℝ) *
              t ^ (k - 2 * (j + 1)) * b ^ (2 * (j + 1)) := by positivity
          nlinarith
        rw [← Finset.mul_sum] at hstep1
        refine le_trans hstep1 ?_
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hbin : (t + b) ^ k - t ^ k =
            ∑ m ∈ Finset.Ico 1 (k + 1), (Nat.choose k m : ℝ) * t ^ (k - m) * b ^ m := by
          have hb_pow := add_pow b t k
          rw [add_comm b t] at hb_pow
          rw [hb_pow, Finset.sum_range_succ']
          simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
            add_sub_cancel_right]
          refine Finset.sum_bij (fun m _ => m + 1) (fun m hm => ?_) (fun _ _ _ _ h => by omega)
            (fun m hm => ⟨m - 1, ?_, by simp only [Finset.mem_Ico] at hm; omega⟩) (fun m _ => by ring)
          · simp only [Finset.mem_range, Finset.mem_Ico] at hm ⊢; omega
          · simp only [Finset.mem_range, Finset.mem_Ico] at hm ⊢; omega
        rw [hbin]
        have hinj :
            ∑ j ∈ Finset.range (k / 2),
              (Nat.choose k (2 * (j + 1)) : ℝ) * t ^ (k - 2 * (j + 1)) * b ^ (2 * (j + 1)) =
            ∑ m ∈ (Finset.range (k / 2)).image (fun j => 2 * (j + 1)),
              (Nat.choose k m : ℝ) * t ^ (k - m) * b ^ m := by
          rw [Finset.sum_image]
          intro a _ c _ hac; dsimp only at hac; omega
        rw [hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => by positivity)
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
        simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢
        omega
      linarith
    have htk_le : t ^ k ≤ (t + b) ^ k := pow_le_pow_left₀ ht (by linarith) k
    have htbk_le1 : (t + b) ^ k ≤ 1 := pow_le_one₀ (by linarith) htb
    have htk_le_t : t ^ k ≤ t := by
      have h1 : t ^ k ≤ t ^ 1 := pow_le_pow_of_le_one ht (by linarith) (by omega)
      simpa using h1
    have hwick_le_tb : wickPoly k t b ≤ (t + b) ^ k := by linarith
    have hwick_le_1 : wickPoly k t b ≤ 1 := by linarith
    have hgap_t : (1 / 2 : ℝ) * (1 - t) ≤ 1 - wickPoly k t b := by linarith
    have hgap_b : (1 / 2 : ℝ) * b ≤ 1 - wickPoly k t b := by linarith
    refine ⟨hwick_half, hwick_le_tb, hwick_le_1, hgap_t, hgap_b, ?_⟩
    constructor
    · intro h1
      have ht1 : t = 1 := by linarith
      have hb0 : b = 0 := by linarith
      exact ⟨ht1, hb0⟩
    · rintro ⟨rfl, rfl⟩
      unfold wickPoly
      rw [Finset.sum_range_succ']
      simp [zero_pow (by omega : 2 * (_ + 1) ≠ 0)]
  · intro t b
    unfold wickPoly
    have h42 : (4 : ℕ) / 2 + 1 = 3 := by decide
    rw [h42, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hc40 : Nat.choose 4 0 = 1 := by decide
    have hc42 : Nat.choose 4 2 = 6 := by decide
    have hc44 : Nat.choose 4 4 = 1 := by decide
    have hc00 : Nat.choose 0 0 = 1 := by decide
    have hc21 : Nat.choose 2 1 = 2 := by decide
    simp only [mul_zero, mul_one, Nat.reduceMul, Nat.reduceSub, hc40, hc42, hc44, hc00, hc21]
    norm_num
  · have h4 : wickPoly 4 0 1 = 3 / 8 := by
      unfold wickPoly
      have h42 : (4 : ℕ) / 2 + 1 = 3 := by decide
      rw [h42, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hc40 : Nat.choose 4 0 = 1 := by decide
      have hc42 : Nat.choose 4 2 = 6 := by decide
      have hc44 : Nat.choose 4 4 = 1 := by decide
      have hc00 : Nat.choose 0 0 = 1 := by decide
      have hc21 : Nat.choose 2 1 = 2 := by decide
      simp only [mul_zero, mul_one, Nat.reduceMul, Nat.reduceSub, hc40, hc42, hc44, hc00, hc21]
      norm_num
    exact ⟨h4, by linarith⟩

end FermionicCLR
