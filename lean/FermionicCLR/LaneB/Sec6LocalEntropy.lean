-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FermionicCLR.Core.CertAndBounds
public import FermionicCLR.Core.Interfaces
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace FermionicCLR

private theorem choose_ratio_step (M j m : ℕ) (hm : m ≤ M) (hj : j + m ≤ M) :
    ((Nat.choose (M - j) m : ℝ) : ℝ) ≥
      (1 - (m : ℝ) * (j : ℝ) / ((M - m + 1 : ℕ) : ℝ)) * (Nat.choose M m : ℝ) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have ihn := ih (by omega) (by omega)
    have hch1 : (n + 1) * Nat.choose (M - j) (n + 1) = (M - j - n) * Nat.choose (M - j) n := by
      have := Nat.choose_succ_right_eq (M - j) n
      linarith
    have hch2 : (n + 1) * Nat.choose M (n + 1) = (M - n) * Nat.choose M n := by
      have := Nat.choose_succ_right_eq M n
      linarith
    have hch1R : ((n + 1 : ℕ) : ℝ) * (Nat.choose (M - j) (n + 1) : ℝ) =
        ((M - j - n : ℕ) : ℝ) * (Nat.choose (M - j) n : ℝ) := by exact_mod_cast hch1
    have hch2R : ((n + 1 : ℕ) : ℝ) * (Nat.choose M (n + 1) : ℝ) =
        ((M - n : ℕ) : ℝ) * (Nat.choose M n : ℝ) := by exact_mod_cast hch2
    have hden_pos : (0 : ℝ) < ((M - n : ℕ) : ℝ) := by
      have : 1 ≤ M - n := by omega
      exact_mod_cast this
    have hden2_pos : (0 : ℝ) < ((M - n + 1 : ℕ) : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsub_eq : ((M - j - n : ℕ) : ℝ) = ((M - n : ℕ) : ℝ) - (j : ℝ) := by
      have : M - j - n + j = M - n := by omega
      have hcast : ((M - j - n : ℕ) : ℝ) + (j : ℝ) = ((M - n : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hstep_fac : ((M - j - n : ℕ) : ℝ) / ((M - n : ℕ) : ℝ) =
        1 - (j : ℝ) / ((M - n : ℕ) : ℝ) := by
      rw [hsub_eq, sub_div, div_self (ne_of_gt hden_pos)]
    have hmon : (n : ℝ) * (j : ℝ) / ((M - n + 1 : ℕ) : ℝ) ≤
        (n : ℝ) * (j : ℝ) / ((M - n : ℕ) : ℝ) := by
      refine div_le_div_of_nonneg_left (by positivity) hden_pos ?_
      have : M - n ≤ M - n + 1 := by omega
      exact_mod_cast this
    have hnn_ch : 0 ≤ (Nat.choose M n : ℝ) := Nat.cast_nonneg _
    have hnn_fac : 0 ≤ ((M - j - n : ℕ) : ℝ) := Nat.cast_nonneg _
    have hprod_ge :
        (1 - (j : ℝ) / ((M - n : ℕ) : ℝ)) * (1 - (n : ℝ) * (j : ℝ) / ((M - n : ℕ) : ℝ)) ≥
        1 - ((n + 1 : ℕ) : ℝ) * (j : ℝ) / ((M - n : ℕ) : ℝ) := by
      have hsq : 0 ≤ (j : ℝ) / ((M - n : ℕ) : ℝ) * ((n : ℝ) * (j : ℝ) / ((M - n : ℕ) : ℝ)) := by
        positivity
      push_cast
      linarith [show (1 - (j : ℝ) / ((M - n : ℕ) : ℝ)) * (1 - (n : ℝ) * (j : ℝ) / ((M - n : ℕ) : ℝ)) =
        1 - ((n : ℝ) + 1) * (j : ℝ) / ((M - n : ℕ) : ℝ) +
          (j : ℝ) / ((M - n : ℕ) : ℝ) * ((n : ℝ) * (j : ℝ) / ((M - n : ℕ) : ℝ)) by ring]
    have hsub_eq2 : (M - (n + 1) + 1 : ℕ) = M - n := by omega
    rw [hsub_eq2]
    have hkey : ((n + 1 : ℕ) : ℝ) * (Nat.choose (M - j) (n + 1) : ℝ) ≥
        ((n + 1 : ℕ) : ℝ) *
          ((1 - ((n + 1 : ℕ) : ℝ) * (j : ℝ) / ((M - n : ℕ) : ℝ)) * (Nat.choose M (n + 1) : ℝ)) := by
      rw [hch1R, show ((n + 1 : ℕ) : ℝ) *
          ((1 - ((n + 1 : ℕ) : ℝ) * (j : ℝ) / ((M - n : ℕ) : ℝ)) * (Nat.choose M (n + 1) : ℝ)) =
          (1 - ((n + 1 : ℕ) : ℝ) * (j : ℝ) / ((M - n : ℕ) : ℝ)) *
            (((n + 1 : ℕ) : ℝ) * (Nat.choose M (n + 1) : ℝ)) by ring, hch2R]
      have h1 : ((M - j - n : ℕ) : ℝ) * (Nat.choose (M - j) n : ℝ) ≥
          ((M - j - n : ℕ) : ℝ) *
            ((1 - (n : ℝ) * (j : ℝ) / ((M - n : ℕ) : ℝ)) * (Nat.choose M n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hnn_fac
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hnn_ch) ihn
      have h2 : ((M - j - n : ℕ) : ℝ) *
          ((1 - (n : ℝ) * (j : ℝ) / ((M - n : ℕ) : ℝ)) * (Nat.choose M n : ℝ)) =
          ((1 - (j : ℝ) / ((M - n : ℕ) : ℝ)) * (1 - (n : ℝ) * (j : ℝ) / ((M - n : ℕ) : ℝ))) *
            (((M - n : ℕ) : ℝ) * (Nat.choose M n : ℝ)) := by
        rw [← hstep_fac]; field_simp [ne_of_gt hden_pos]
      rw [h2] at h1
      have h3 : ((1 - (j : ℝ) / ((M - n : ℕ) : ℝ)) * (1 - (n : ℝ) * (j : ℝ) / ((M - n : ℕ) : ℝ))) *
          (((M - n : ℕ) : ℝ) * (Nat.choose M n : ℝ)) ≥
          (1 - ((n + 1 : ℕ) : ℝ) * (j : ℝ) / ((M - n : ℕ) : ℝ)) *
            (((M - n : ℕ) : ℝ) * (Nat.choose M n : ℝ)) :=
        mul_le_mul_of_nonneg_right hprod_ge (by positivity)
      linarith
    nlinarith

private theorem complex_norm_sq_sub_expand (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (u * star v).re + ‖v‖ ^ 2 := by
  have h1 : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z := fun z => by
    rw [Complex.normSq_eq_norm_sq]
  rw [h1, h1, h1, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- **C10 (Sections 4.9, 5.4, 6.4, and 6.5 — Particle–Hole Local Stability Combinatorics,
Mixed-State Purity Convexity, and Rényi-2 / von Neumann Entropy Bound with Equality):**
1. Excitation count bound (Lemma 6.5): for decreasing `1 ≥ x_0 ≥ ... ≥ x_{d-1} ≥ 0`
   summing to `N ≤ d`, `m = ∑_{i ≥ N} x_i = ∑_{i < N} (1 - x_i) ≤ ∑_i x_i(1 - x_i) = Δ`.
2. Binomial lower bounds (Eq. (F7)):
   - Universal: for `1 ≤ k ≤ N` and `0 ≤ r ≤ N`,
     `C(N, k) - C(N - r, k) ≥ (r / k) C(N - 1, k - 1)`.
   - Small-excitation: for `2 ≤ k`, `8 * k ^ 2 ≤ N`, and `r ≤ N / (8 * k)`,
     `C(N, k) - C(N - r, k) ≥ (3 / 4) r C(N - 1, k - 1)`.
   - Combined Eq. (F6)–(F8) algebra yielding `D_k ≥ C(N-1, k-1) (min(1/2, 2/k) - ε) m`.
3. Mixed-state squared-norm convexity with exact equality iff all components coincide.
4. Discrete Rényi-2 / Shannon entropy bound `shannonEntropy p ≥ -Real.log (∑ p_i²)`,
   with equality iff all positive `p_i` equal `∑ p_j²`.
5. Universal pure-to-mixed purity & entropy lifting on `MixedStateRDMSystem`:
   `∑ (evals s)² ≤ 1/M` and `shannonEntropy evals ≥ Real.log M`, with equality in EITHER
   iff every pure component is Slater and all `rhoK a` coincide. -/
theorem c10_part2_local_stability_and_entropy_convexity :
    (∀ (d N : ℕ) (x : Fin d → ℝ),
      N ≤ d →
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      (∀ i j : Fin d, i ≤ j → x j ≤ x i) →
      (∑ i : Fin d, x i = (N : ℝ)) →
      let m := ∑ i ∈ Finset.univ.filter (fun i : Fin d => N ≤ i.val), x i
      let mHole := ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < N), (1 - x i)
      let Δ := ∑ i : Fin d, x i * (1 - x i)
      m = mHole ∧ m ≤ Δ) ∧
    (∀ k N r : ℕ, 1 ≤ k → k ≤ N → r ≤ N →
      ((Nat.choose N k : ℝ) - (Nat.choose (N - r) k : ℝ)) ≥
        ((r : ℝ) / (k : ℝ)) * (Nat.choose (N - 1) (k - 1) : ℝ)) ∧
    (∀ k N r : ℕ, 2 ≤ k → 8 * k ^ 2 ≤ N → r ≤ N / (8 * k) →
      ((Nat.choose N k : ℝ) - (Nat.choose (N - r) k : ℝ)) ≥
        (3 / 4 : ℝ) * (r : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ)) ∧
    (∀ (k : ℕ) (B ms mb m eps Dk : ℝ),
      1 ≤ k → 0 ≤ B → 0 ≤ ms → 0 ≤ mb → m = ms + mb →
      Dk ≥ B * ((3 / 2 : ℝ) * ms + (2 / (k : ℝ)) * mb) - B * (ms + eps * m) →
      Dk ≥ B * (min ((1 : ℝ) / 2) (2 / (k : ℝ)) - eps) * m) ∧
    (∀ (α ι : Type) [Fintype α] [Fintype ι] (w : α → ℝ) (v : α → ι → ℂ),
      (∀ a, 0 < w a) → (∑ a, w a = 1) →
      (∑ i : ι, ‖∑ a : α, (w a : ℂ) * v a i‖ ^ 2) ≤
        ∑ a : α, w a * (∑ i : ι, ‖v a i‖ ^ 2) ∧
      ((∑ i : ι, ‖∑ a : α, (w a : ℂ) * v a i‖ ^ 2) =
        ∑ a : α, w a * (∑ i : ι, ‖v a i‖ ^ 2) ↔ ∀ a b : α, v a = v b)) ∧
    (∀ (σ : Type) [Fintype σ] (p : σ → ℝ),
      (∀ s, 0 ≤ p s) → (∑ s, p s = 1) →
      0 < ∑ s, p s ^ 2 ∧
      shannonEntropy p ≥ -Real.log (∑ s, p s ^ 2) ∧
      (shannonEntropy p = -Real.log (∑ s, p s ^ 2) ↔
        ∀ s : σ, 0 < p s → p s = ∑ t : σ, p t ^ 2)) ∧
    (∀ (α ι σ : Type) [Fintype α] [Fintype ι] [Fintype σ]
      (S : MixedStateRDMSystem α ι σ),
      (∑ s : σ, S.evals s ^ 2) ≤ (1 : ℝ) / (S.M : ℝ) ∧
      shannonEntropy S.evals ≥ Real.log (S.M : ℝ) ∧
      ((∑ s : σ, S.evals s ^ 2) = (1 : ℝ) / (S.M : ℝ) ↔
        (∀ a : α, S.isSlater a) ∧ (∀ a b : α, S.rhoK a = S.rhoK b)) ∧
      (shannonEntropy S.evals = Real.log (S.M : ℝ) ↔
        (∀ a : α, S.isSlater a) ∧ (∀ a b : α, S.rhoK a = S.rhoK b))) := by
  have hconv : ∀ (α ι : Type) [Fintype α] [Fintype ι] (w : α → ℝ) (v : α → ι → ℂ),
      (∀ a, 0 < w a) → (∑ a, w a = 1) →
      (∑ i : ι, ‖∑ a : α, (w a : ℂ) * v a i‖ ^ 2) ≤
        ∑ a : α, w a * (∑ i : ι, ‖v a i‖ ^ 2) ∧
      ((∑ i : ι, ‖∑ a : α, (w a : ℂ) * v a i‖ ^ 2) =
        ∑ a : α, w a * (∑ i : ι, ‖v a i‖ ^ 2) ↔ ∀ a b : α, v a = v b) := by
    intro α ι _ _ w v hw_pos hw_sum
    let avg : ι → ℂ := fun i => ∑ a : α, (w a : ℂ) * v a i
    have hid :
        (∑ a : α, w a * (∑ i : ι, ‖v a i‖ ^ 2)) - (∑ i : ι, ‖avg i‖ ^ 2) =
        ∑ a : α, w a * (∑ i : ι, ‖v a i - avg i‖ ^ 2) := by
      have hpt : ∀ i : ι,
          (∑ a : α, w a * ‖v a i - avg i‖ ^ 2) =
          (∑ a : α, w a * ‖v a i‖ ^ 2) - ‖avg i‖ ^ 2 := by
        intro i
        have h1 : ∀ a : α, w a * ‖v a i - avg i‖ ^ 2 =
            w a * ‖v a i‖ ^ 2 - 2 * ((w a : ℂ) * v a i * star (avg i)).re + w a * ‖avg i‖ ^ 2 := by
          intro a
          rw [complex_norm_sq_sub_expand]
          have hre : ((w a : ℂ) * v a i * star (avg i)).re = w a * (v a i * star (avg i)).re := by
            rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
          rw [hre]; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, hw_sum, one_mul]
        have hcross : ∑ a : α, ((w a : ℂ) * v a i * star (avg i)).re = ‖avg i‖ ^ 2 := by
          rw [← Complex.re_sum, ← Finset.sum_mul]
          change (avg i * star (avg i)).re = ‖avg i‖ ^ 2
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [hcross]; ring
      calc (∑ a : α, w a * (∑ i : ι, ‖v a i‖ ^ 2)) - (∑ i : ι, ‖avg i‖ ^ 2)
          = ∑ i : ι, ((∑ a : α, w a * ‖v a i‖ ^ 2) - ‖avg i‖ ^ 2) := by
            rw [Finset.sum_sub_distrib]
            congr 1
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
        _ = ∑ i : ι, (∑ a : α, w a * ‖v a i - avg i‖ ^ 2) :=
            Finset.sum_congr rfl fun i _ => (hpt i).symm
        _ = ∑ a : α, w a * (∑ i : ι, ‖v a i - avg i‖ ^ 2) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    have hnn : 0 ≤ ∑ a : α, w a * (∑ i : ι, ‖v a i - avg i‖ ^ 2) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (le_of_lt (hw_pos a))
        (Finset.sum_nonneg fun i _ => sq_nonneg _)
    refine ⟨by linarith, ?_⟩
    constructor
    · intro heq
      have hzero : ∑ a : α, w a * (∑ i : ι, ‖v a i - avg i‖ ^ 2) = 0 := by linarith
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        mul_nonneg (le_of_lt (hw_pos a)) (Finset.sum_nonneg fun i _ => sq_nonneg _))).mp hzero
      have hveq : ∀ a : α, v a = avg := by
        intro a
        have ha := hall0 a (Finset.mem_univ a)
        have hsum0 : ∑ i : ι, ‖v a i - avg i‖ ^ 2 = 0 :=
          (mul_eq_zero.mp ha).resolve_left (ne_of_gt (hw_pos a))
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum0
        funext i
        have hni : ‖v a i - avg i‖ = 0 := sq_eq_zero_iff.mp (hi0 i (Finset.mem_univ i))
        exact sub_eq_zero.mp (norm_eq_zero.mp hni)
      intro a b
      rw [hveq a, hveq b]
    · intro hall
      suffices hzero : ∑ a : α, w a * (∑ i : ι, ‖v a i - avg i‖ ^ 2) = 0 by linarith
      refine Finset.sum_eq_zero fun a _ => ?_
      have havg : avg = v a := by
        funext i
        simp only [avg]
        have h1 : ∀ b : α, (w b : ℂ) * v b i = (w b : ℂ) * v a i := fun b => by rw [hall b a]
        simp_rw [h1, ← Finset.sum_mul, ← Complex.ofReal_sum, hw_sum, Complex.ofReal_one, one_mul]
      rw [havg]
      simp
  have hent : ∀ (σ : Type) [Fintype σ] (p : σ → ℝ),
      (∀ s, 0 ≤ p s) → (∑ s, p s = 1) →
      0 < ∑ s, p s ^ 2 ∧
      shannonEntropy p ≥ -Real.log (∑ s, p s ^ 2) ∧
      (shannonEntropy p = -Real.log (∑ s, p s ^ 2) ↔
        ∀ s : σ, 0 < p s → p s = ∑ t : σ, p t ^ 2) := by
    intro σ _ p hp_nn hp_sum
    set P : ℝ := ∑ s : σ, p s ^ 2
    have hP_pos : 0 < P := by
      have hP_nn : 0 ≤ P := Finset.sum_nonneg fun s _ => sq_nonneg (p s)
      rcases eq_or_lt_of_le hP_nn with h0 | hpos
      · exfalso
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg (p s))).mp h0.symm
        have hsum0 : ∑ s : σ, p s = 0 :=
          Finset.sum_eq_zero fun s _ => sq_eq_zero_iff.mp (hall s (Finset.mem_univ s))
        linarith
      · exact hpos
    have hP_ne : P ≠ 0 := ne_of_gt hP_pos
    have hdiff_eq :
        shannonEntropy p - (-Real.log P) =
        ∑ s : σ, (p s * (Real.log P - Real.log (p s)) - (p s - p s ^ 2 / P)) := by
      unfold shannonEntropy
      have hsum_id : ∑ s : σ, (p s - p s ^ 2 / P) = 0 := by
        rw [Finset.sum_sub_distrib, hp_sum]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        change 1 - P * P⁻¹ = 0
        rw [mul_inv_cancel₀ hP_ne, sub_self]
      rw [Finset.sum_sub_distrib, hsum_id, sub_zero]
      have h1 : ∀ s : σ, p s * (Real.log P - Real.log (p s)) =
          p s * Real.log P - p s * Real.log (p s) := fun s => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      ring
    have hterm_nn : ∀ s : σ,
        0 ≤ p s * (Real.log P - Real.log (p s)) - (p s - p s ^ 2 / P) := by
      intro s
      rcases eq_or_lt_of_le (hp_nn s) with h0 | hpos
      · rw [← h0]; simp
      · have hlog := Real.log_le_sub_one_of_pos (div_pos hpos hP_pos)
        rw [Real.log_div (ne_of_gt hpos) hP_ne] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
        have hmul_eq : p s * (p s / P - 1) = p s ^ 2 / P - p s := by ring
        linarith
    have hge : shannonEntropy p ≥ -Real.log P := by
      have : 0 ≤ ∑ s : σ, (p s * (Real.log P - Real.log (p s)) - (p s - p s ^ 2 / P)) :=
        Finset.sum_nonneg fun s _ => hterm_nn s
      linarith
    refine ⟨hP_pos, hge, ?_⟩
    constructor
    · intro heq s hs_pos
      have hsum0 : ∑ t : σ, (p t * (Real.log P - Real.log (p t)) - (p t - p t ^ 2 / P)) = 0 := by
        linarith
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hterm_nn t)).mp hsum0 s
        (Finset.mem_univ s)
      by_contra hne
      have hratio_ne : p s / P ≠ 1 := by
        intro h1
        apply hne
        exact (div_eq_one_iff_eq hP_ne).mp h1
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hs_pos hP_pos) hratio_ne
      rw [Real.log_div (ne_of_gt hs_pos) hP_ne] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt hs_pos
      have hmul_eq : p s * (p s / P - 1) = p s ^ 2 / P - p s := by ring
      linarith
    · intro hall
      suffices hsum0 : ∑ s : σ, (p s * (Real.log P - Real.log (p s)) - (p s - p s ^ 2 / P)) = 0 by
        linarith
      refine Finset.sum_eq_zero fun s _ => ?_
      rcases eq_or_lt_of_le (hp_nn s) with h0 | hs_pos
      · rw [← h0]; simp
      · rw [hall s hs_pos]; field_simp [hP_ne]; ring
  refine ⟨?_, ?_, ?_, ?_, hconv, hent, ?_⟩
  · intro d N x hNd hx hx_dec hx_sum
    dsimp only
    set S_hi := Finset.univ.filter (fun i : Fin d => N ≤ i.val)
    set S_lo := Finset.univ.filter (fun i : Fin d => i.val < N)
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [S_lo, S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hunion : S_lo ∪ S_hi = Finset.univ := by
      ext i
      simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      omega
    have hcard_lo : S_lo.card = N := by
      have hbij : S_lo.card = (Finset.univ : Finset (Fin N)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, by simp [S_lo], by ext; rfl⟩)
      simpa using hbij
    have hsplit : ∑ i : Fin d, x i = (∑ i ∈ S_lo, x i) + (∑ i ∈ S_hi, x i) := by
      rw [← Finset.sum_union hdisj, hunion]
    have hm_eq : (∑ i ∈ S_hi, x i) = ∑ i ∈ S_lo, (1 - x i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_lo]
      linarith
    refine ⟨hm_eq, ?_⟩
    by_cases hNd_eq : N = d
    · have hempty : S_hi = ∅ := by
        ext i; simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hempty, Finset.sum_empty]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i).1 (by linarith [(hx i).2])
    · have hNlt : N < d := by omega
      let pivot : Fin d := ⟨N, hNlt⟩
      have hΔ_split : ∑ i : Fin d, x i * (1 - x i) =
          (∑ i ∈ S_lo, x i * (1 - x i)) + (∑ i ∈ S_hi, x i * (1 - x i)) := by
        rw [← Finset.sum_union hdisj, hunion]
      have hlo_ge : x pivot * (∑ i ∈ S_lo, (1 - x i)) ≤ ∑ i ∈ S_lo, x i * (1 - x i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hilt : i.val < N := (Finset.mem_filter.mp hi).2
        have hle : i ≤ pivot := Fin.le_def.mpr (by dsimp only [pivot]; omega)
        exact mul_le_mul_of_nonneg_right (hx_dec i pivot hle) (by linarith [(hx i).2])
      have hhi_ge : (1 - x pivot) * (∑ i ∈ S_hi, x i) ≤ ∑ i ∈ S_hi, x i * (1 - x i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hige : N ≤ i.val := (Finset.mem_filter.mp hi).2
        have hle : pivot ≤ i := Fin.le_def.mpr hige
        have h1 : 1 - x pivot ≤ 1 - x i := by linarith [hx_dec pivot i hle]
        have h2 := mul_le_mul_of_nonneg_right h1 (hx i).1
        linarith
      rw [hΔ_split, ← hm_eq] at *
      linarith
  · intro k N r hk hkN hrN
    have hch_kN : (k : ℝ) * (Nat.choose N k : ℝ) = (N : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ) := by
      have hnat : k * Nat.choose N k = N * Nat.choose (N - 1) (k - 1) := by
        rcases k with _ | k'
        · omega
        · rcases N with _ | N'
          · omega
          · simp only [Nat.add_sub_cancel]
            have := Nat.add_one_mul_choose_eq N' k'
            linarith
      exact_mod_cast hnat
    have hbound_nat : Nat.choose (N - r) k * N ≤ (N - r) * Nat.choose N k := by
      by_cases hkr : k ≤ N - r
      · have h1 : k * Nat.choose (N - r) k = (N - r) * Nat.choose (N - r - 1) (k - 1) := by
          rcases k with _ | k'
          · omega
          · have hpos : 1 ≤ N - r := by omega
            have h2 := Nat.add_one_mul_choose_eq (N - r - 1) k'
            rw [Nat.sub_add_cancel hpos] at h2
            simp only [Nat.add_sub_cancel]
            linarith
        have h2 : Nat.choose (N - r - 1) (k - 1) ≤ Nat.choose (N - 1) (k - 1) :=
          Nat.choose_le_choose (k - 1) (by omega)
        have h3 : k * Nat.choose N k = N * Nat.choose (N - 1) (k - 1) := by
          rcases k with _ | k'
          · omega
          · rcases N with _ | N'
            · omega
            · simp only [Nat.add_sub_cancel]
              have := Nat.add_one_mul_choose_eq N' k'
              linarith
        have hmul : k * (Nat.choose (N - r) k * N) ≤ k * ((N - r) * Nat.choose N k) := by
          calc k * (Nat.choose (N - r) k * N)
              = (k * Nat.choose (N - r) k) * N := by ring
            _ = (N - r) * Nat.choose (N - r - 1) (k - 1) * N := by rw [h1]
            _ ≤ (N - r) * Nat.choose (N - 1) (k - 1) * N := by gcongr
            _ = (N - r) * (N * Nat.choose (N - 1) (k - 1)) := by ring
            _ = (N - r) * (k * Nat.choose N k) := by rw [← h3]
            _ = k * ((N - r) * Nat.choose N k) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      · have hzero : Nat.choose (N - r) k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hzero, zero_mul]; exact Nat.zero_le _
    have hboundR : (Nat.choose (N - r) k : ℝ) * (N : ℝ) ≤ ((N : ℝ) - (r : ℝ)) * (Nat.choose N k : ℝ) := by
      have hcast : ((Nat.choose (N - r) k * N : ℕ) : ℝ) ≤ (((N - r) * Nat.choose N k : ℕ) : ℝ) := by
        exact_mod_cast hbound_nat
      push_cast [Nat.cast_sub hrN] at hcast
      exact hcast
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have h1 : (r : ℝ) * (Nat.choose N k : ℝ) ≤ ((Nat.choose N k : ℝ) - (Nat.choose (N - r) k : ℝ)) * (N : ℝ) := by
      linarith
    have h2 : ((r : ℝ) / (k : ℝ)) * (Nat.choose (N - 1) (k - 1) : ℝ) * (N : ℝ) =
        (r : ℝ) * (Nat.choose N k : ℝ) := by
      field_simp [ne_of_gt hk_pos]
      nlinarith [hch_kN]
    nlinarith
  · intro k N r hk hN hr
    have hrN : r ≤ N := by
      have : r ≤ N / (8 * k) := hr
      have : N / (8 * k) ≤ N := Nat.div_le_self N (8 * k)
      omega
    have htele : ∀ m : ℕ, m ≤ r →
        (Nat.choose N k : ℝ) - (Nat.choose (N - m) k : ℝ) =
        ∑ j ∈ Finset.range m, (Nat.choose (N - 1 - j) (k - 1) : ℝ) := by
      intro m hm
      induction m with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ← ih (by omega)]
        have hpas : Nat.choose (N - t) k = Nat.choose (N - 1 - t) (k - 1) + Nat.choose (N - 1 - t) k := by
          have hpos : 1 ≤ N - t := by omega
          have heq1 : N - t = (N - 1 - t) + 1 := by omega
          have heq2 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [heq1, heq2]
          rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← heq2]
        have hsub : N - (t + 1) = N - 1 - t := by omega
        rw [hsub]
        have hpasR : (Nat.choose (N - t) k : ℝ) =
            (Nat.choose (N - 1 - t) (k - 1) : ℝ) + (Nat.choose (N - 1 - t) k : ℝ) := by
          exact_mod_cast hpas
        linarith
    rw [htele r le_rfl]
    have hterm : ∀ j ∈ Finset.range r,
        (3 / 4 : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ) ≤ (Nat.choose (N - 1 - j) (k - 1) : ℝ) := by
      intro j hj
      have hjr : j < r := Finset.mem_range.mp hj
      have hr8 : r * (8 * k) ≤ N := by
        have := Nat.mul_le_mul_right (8 * k) hr
        exact le_trans this (Nat.div_mul_le_self N (8 * k))
      have hk2_ge : k ≤ k ^ 2 := by nlinarith
      have h8k_le : 8 * k ≤ N := by omega
      have hr16 : r * 16 ≤ N := by nlinarith
      have hstep := choose_ratio_step (N - 1) j (k - 1) (by omega) (by omega)
      have hfrac : ((k - 1 : ℕ) : ℝ) * (j : ℝ) / ((N - 1 - (k - 1) + 1 : ℕ) : ℝ) ≤ 1 / 4 := by
        have hden_pos : (0 : ℝ) < ((N - 1 - (k - 1) + 1 : ℕ) : ℝ) := by
          have : 1 ≤ N - 1 - (k - 1) + 1 := by omega
          exact_mod_cast this
        rw [div_le_iff₀ hden_pos]
        have hnat_ineq : 4 * ((k - 1) * j) ≤ N - 1 - (k - 1) + 1 := by
          have hkj : (k - 1) * j ≤ r * k := by
            have h1 : k - 1 ≤ k := by omega
            have h2 : j ≤ r := by omega
            calc (k - 1) * j ≤ k * r := Nat.mul_le_mul h1 h2
              _ = r * k := Nat.mul_comm k r
          have h8rk : 8 * (r * k) ≤ N := by linarith
          omega
        have hR : (4 : ℝ) * (((k - 1 : ℕ) : ℝ) * (j : ℝ)) ≤ ((N - 1 - (k - 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat_ineq
        linarith
      have hnn : 0 ≤ (Nat.choose (N - 1) (k - 1) : ℝ) := Nat.cast_nonneg _
      calc (3 / 4 : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ)
          ≤ (1 - ((k - 1 : ℕ) : ℝ) * (j : ℝ) / ((N - 1 - (k - 1) + 1 : ℕ) : ℝ)) *
              (Nat.choose (N - 1) (k - 1) : ℝ) := by nlinarith
        _ ≤ (Nat.choose (N - 1 - j) (k - 1) : ℝ) := hstep
    calc (3 / 4 : ℝ) * (r : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ)
        = ∑ _j ∈ Finset.range r, (3 / 4 : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ Finset.range r, (Nat.choose (N - 1 - j) (k - 1) : ℝ) :=
          Finset.sum_le_sum hterm
  · intro k B ms mb m eps Dk _hk hB hms hmb hm hDk
    have h1 : min ((1 : ℝ) / 2) (2 / (k : ℝ)) * m ≤ (1 / 2 : ℝ) * ms + (2 / (k : ℝ)) * mb := by
      rw [hm, mul_add]
      have ha : min ((1 : ℝ) / 2) (2 / (k : ℝ)) * ms ≤ (1 / 2 : ℝ) * ms :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hms
      have hb : min ((1 : ℝ) / 2) (2 / (k : ℝ)) * mb ≤ (2 / (k : ℝ)) * mb :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hmb
      linarith
    have h2 : B * (min ((1 : ℝ) / 2) (2 / (k : ℝ)) * m) ≤
        B * ((1 / 2 : ℝ) * ms + (2 / (k : ℝ)) * mb) :=
      mul_le_mul_of_nonneg_left h1 hB
    linarith
  · intro α ι σ _ _ _ S
    have hM_pos : (0 : ℝ) < (S.M : ℝ) := by exact_mod_cast S.hM
    have hM_ne : (S.M : ℝ) ≠ 0 := ne_of_gt hM_pos
    obtain ⟨hcv_le, hcv_eq⟩ := hconv α ι S.w S.rhoK S.hw_pos S.hw_sum
    obtain ⟨hP_pos, hent_ge, hent_eq⟩ := hent σ S.evals S.hevals_nonneg S.hevals_sum
    have havg_le : ∑ a : α, S.w a * (∑ i : ι, ‖S.rhoK a i‖ ^ 2) ≤ (1 : ℝ) / (S.M : ℝ) := by
      calc ∑ a : α, S.w a * (∑ i : ι, ‖S.rhoK a i‖ ^ 2)
          ≤ ∑ a : α, S.w a * ((1 : ℝ) / (S.M : ℝ)) :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (S.hPure a).1 (le_of_lt (S.hw_pos a))
        _ = (1 : ℝ) / (S.M : ℝ) := by rw [← Finset.sum_mul, S.hw_sum, one_mul]
    have hsq_le : ∑ s : σ, S.evals s ^ 2 ≤ (1 : ℝ) / (S.M : ℝ) := by
      rw [S.hevals_sq]; exact le_trans hcv_le havg_le
    have hlog_ge : shannonEntropy S.evals ≥ Real.log (S.M : ℝ) := by
      have h1 : Real.log (∑ s : σ, S.evals s ^ 2) ≤ Real.log ((1 : ℝ) / (S.M : ℝ)) :=
        Real.log_le_log hP_pos hsq_le
      rw [one_div, Real.log_inv] at h1
      linarith
    have hsq_iff :
        (∑ s : σ, S.evals s ^ 2) = (1 : ℝ) / (S.M : ℝ) ↔
        (∀ a : α, S.isSlater a) ∧ (∀ a b : α, S.rhoK a = S.rhoK b) := by
      constructor
      · intro heq
        have hcv_eq_val : (∑ i : ι, ‖∑ a : α, (S.w a : ℂ) * S.rhoK a i‖ ^ 2) =
            ∑ a : α, S.w a * (∑ i : ι, ‖S.rhoK a i‖ ^ 2) := by
          rw [S.hevals_sq] at heq; linarith
        have havg_eq_val : ∑ a : α, S.w a * (∑ i : ι, ‖S.rhoK a i‖ ^ 2) = (1 : ℝ) / (S.M : ℝ) := by
          rw [S.hevals_sq] at heq; linarith
        refine ⟨?_, hcv_eq.mp hcv_eq_val⟩
        intro a
        have hdiff0 : ∑ b : α, S.w b * ((1 : ℝ) / (S.M : ℝ) - ∑ i : ι, ‖S.rhoK b i‖ ^ 2) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S.hw_sum, one_mul]
          linarith
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
          mul_nonneg (le_of_lt (S.hw_pos b)) (by linarith [(S.hPure b).1]))).mp hdiff0 a
            (Finset.mem_univ a)
        have ha_eq : ∑ i : ι, ‖S.rhoK a i‖ ^ 2 = (1 : ℝ) / (S.M : ℝ) := by
          have := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (S.hw_pos a))
          linarith
        exact (S.hPure a).2.mp ha_eq
      · rintro ⟨hsl, hsame⟩
        rw [S.hevals_sq, hcv_eq.mpr hsame]
        have h1 : ∀ a : α, S.w a * (∑ i : ι, ‖S.rhoK a i‖ ^ 2) = S.w a * ((1 : ℝ) / (S.M : ℝ)) :=
          fun a => by rw [(S.hPure a).2.mpr (hsl a)]
        simp_rw [h1, ← Finset.sum_mul, S.hw_sum, one_mul]
    refine ⟨hsq_le, hlog_ge, hsq_iff, ?_⟩
    constructor
    · intro heq
      have hlog_eq : -Real.log (∑ s : σ, S.evals s ^ 2) = Real.log (S.M : ℝ) := by
        have h1 : Real.log (∑ s : σ, S.evals s ^ 2) ≤ -Real.log (S.M : ℝ) := by
          have := Real.log_le_log hP_pos hsq_le
          rwa [one_div, Real.log_inv] at this
        linarith
      have hsq_eq : ∑ s : σ, S.evals s ^ 2 = (1 : ℝ) / (S.M : ℝ) := by
        have h1 : Real.log (∑ s : σ, S.evals s ^ 2) = Real.log ((1 : ℝ) / (S.M : ℝ)) := by
          rw [one_div, Real.log_inv]; linarith
        exact Real.log_injOn_pos hP_pos (div_pos one_pos hM_pos) h1
      exact hsq_iff.mp hsq_eq
    · rintro ⟨hsl, hsame⟩
      have hsq_eq : ∑ s : σ, S.evals s ^ 2 = (1 : ℝ) / (S.M : ℝ) := hsq_iff.mpr ⟨hsl, hsame⟩
      have hflat : ∀ s : σ, 0 < S.evals s → S.evals s = ∑ t : σ, S.evals t ^ 2 := by
        intro s hs
        rw [hsq_eq]
        exact S.hSlaterFlat hsl hsame s hs
      rw [hent_eq.mpr hflat, hsq_eq, one_div, Real.log_inv, neg_neg]

end FermionicCLR
