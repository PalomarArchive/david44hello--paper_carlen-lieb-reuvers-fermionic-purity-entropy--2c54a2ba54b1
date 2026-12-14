-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FermionicCLR.Core.FockSpace
import FermionicCLR.LaneA.Sec2FockMajtey
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Hodge-Dual Particle–Hole Identity and Disjoint-Slater Cumulant Saturation (`c02`)

Proves `FermionicCLR.c02_hodge_particle_hole_and_disjoint_slater` unconditionally on `Fock d`:
- antiunitarity, degree shift, exact intertwining `annih i (hodgeStar ψ) = hodgeStar (creat i ψ)`,
  and exact four-field CAR normal ordering of `a_j a_i a_k† a_l†`;
- Theorem 1.3(2) (`D₂(⋆ψ) = D₂(ψ) + (d - 2N) Δ(ψ)`) for all `d ≥ N` in natural orbitals;
- Open Question 7.3 saturation witness `disjointSlaterSuperpos N` (`L / Δ = N - 1/2`, `N ≥ 3`).
-/

@[expose] public section

open scoped BigOperators

namespace FermionicCLR

/-! ### Basic Hodge star and CAR normal-ordering lemmas -/

private theorem hodgeSign_mul_self {d : ℕ} (S : Finset (Fin d)) :
    hodgeSign S * hodgeSign S = 1 := by
  unfold hodgeSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private theorem hodgeSign_conj {d : ℕ} (S : Finset (Fin d)) :
    starRingEnd ℂ (hodgeSign S) = hodgeSign S := by
  unfold hodgeSign; simp

private theorem hodgeStar_isNParticle {d N : ℕ} (ψ : Fock d) (hψ : IsNParticle d N ψ) :
    IsNParticle d (d - N) (hodgeStar ψ) := by
  intro S hcard
  unfold hodgeStar
  have hcomp : Sᶜ.card ≠ N := by
    intro h
    have hc : S.card + Sᶜ.card = d := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    exact hcard (by omega)
  rw [hψ Sᶜ hcomp, map_zero, zero_mul]

private theorem hodgeStar_inner {d : ℕ} (ψ φ : Fock d) :
    fockInner (hodgeStar ψ) (hodgeStar φ) = starRingEnd ℂ (fockInner ψ φ) := by
  unfold fockInner hodgeStar
  rw [map_sum]
  refine Finset.sum_nbij' (fun S : Finset (Fin d) => Sᶜ) (fun S => Sᶜ) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_univ _
  · intro S _; exact compl_compl S
  · intro S _; exact compl_compl S
  · intro S _
    rw [map_mul, map_mul, hodgeSign_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hs := hodgeSign_mul_self S
    linear_combination (ψ Sᶜ * starRingEnd ℂ (φ Sᶜ)) * hs

private theorem annih_hodgeStar {d : ℕ} (i : Fin d) (ψ : Fock d) :
    annih i (hodgeStar ψ) = hodgeStar (creat i ψ) := by
  funext S
  unfold annih creat hodgeStar
  by_cases hi : i ∈ S
  · have hic : i ∉ Sᶜ := by simp [hi]
    simp [hi, hic]
  · have hic : i ∈ Sᶜ := by simp [hi]
    simp only [hi, hic, ↓reduceIte]
    have hcomp : (insert i S)ᶜ = Sᶜ.erase i := by
      ext x; simp [Finset.mem_erase]
    rw [hcomp, map_mul]
    have hjw_conj : starRingEnd ℂ (jwSign (Sᶜ.erase i) i) = jwSign (Sᶜ.erase i) i := by
      unfold jwSign; simp
    rw [hjw_conj]
    have hsign : jwSign S i * hodgeSign (insert i S) = jwSign (Sᶜ.erase i) i * hodgeSign S := by
      unfold jwSign hodgeSign
      rw [Finset.sum_insert hi, pow_add, ← mul_assoc, ← pow_add]
      have hcard_add : (S.filter (· < i)).card + (Sᶜ.filter (· < i)).card = i.val := by
        have hdisj : Disjoint (S.filter (· < i)) (Sᶜ.filter (· < i)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_compl] at hx1 hx2
          exact hx2.1 hx1.1
        rw [← Finset.card_union_of_disjoint hdisj]
        have hunion : S.filter (· < i) ∪ Sᶜ.filter (· < i) = Finset.univ.filter (· < i) := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ,
            true_and]; tauto
        rw [hunion]
        have hbij : (Finset.univ.filter (fun x : Fin d => x < i)).card = i.val := by
          have h1 : Finset.univ.filter (fun x : Fin d => x < i) =
              (Finset.range i.val).attach.image (fun m => ⟨m.val, lt_trans (Finset.mem_range.mp m.2) i.isLt⟩) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists]
            constructor
            · intro hx; exact ⟨x.val, Finset.mem_range.mpr hx, rfl⟩
            · rintro ⟨m, hm, rfl⟩; exact Finset.mem_range.mp hm
          rw [h1, Finset.card_image_of_injective]
          · rw [Finset.card_attach, Finset.card_range]
          · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        exact hbij
      have herase : (Sᶜ.erase i).filter (· < i) = Sᶜ.filter (· < i) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · exact fun h => ⟨h.1.2, h.2⟩
        · exact fun h => ⟨⟨ne_of_lt h.2, h.1⟩, h.2⟩
      rw [herase]
      have hpow : (-1 : ℂ) ^ ((S.filter (· < i)).card + i.val) =
          (-1 : ℂ) ^ (Sᶜ.filter (· < i)).card := by
        rw [← hcard_add, ← add_assoc, ← two_mul, pow_add, pow_mul]
        norm_num
      rw [hpow]
    linear_combination starRingEnd ℂ (ψ (Sᶜ.erase i)) * hsign

private theorem car_normal_order_4 {d : ℕ} (i j k l : Fin d) (ψ : Fock d) (S : Finset (Fin d)) :
    annih j (annih i (creat k (creat l ψ))) S =
      ((if i = k ∧ j = l then (1 : ℂ) else 0) - (if i = l ∧ j = k then 1 else 0)) * ψ S
      - (if i = k then creat l (annih j ψ) S else 0)
      - (if j = l then creat k (annih i ψ) S else 0)
      + (if i = l then creat k (annih j ψ) S else 0)
      + (if j = k then creat l (annih i ψ) S else 0)
      + creat k (creat l (annih j (annih i ψ))) S := by
  have hCAR := c01_fock_car_slater_and_majtey_obstruction.1 d
  have hAC : ∀ a b : Fin d, ∀ φ : Fock d, ∀ T,
      annih a (creat b φ) T = (if a = b then φ T else 0) - creat b (annih a φ) T := fun a b φ T => by
    have := (hCAR a b φ T).2.2; linear_combination this
  have hAnn_lin : ∀ a : Fin d, ∀ φ₁ φ₂ : Fock d, ∀ T,
      annih a (fun X => φ₁ X - φ₂ X) T = annih a φ₁ T - annih a φ₂ T := by
    intro a φ₁ φ₂ T; unfold annih; split_ifs <;> ring
  have hAnn_ite : ∀ (P : Prop) [Decidable P] (a : Fin d) (φ : Fock d) (T : Finset (Fin d)),
      annih a (fun X => if P then φ X else 0) T = if P then annih a φ T else 0 := by
    intro P _ a φ T; by_cases hP : P <;> simp [hP, annih]
  have hCr_lin : ∀ a : Fin d, ∀ φ₁ φ₂ : Fock d, ∀ T,
      creat a (fun X => φ₁ X - φ₂ X) T = creat a φ₁ T - creat a φ₂ T := by
    intro a φ₁ φ₂ T; unfold creat; split_ifs <;> ring
  have hCr_ite : ∀ (P : Prop) [Decidable P] (a : Fin d) (φ : Fock d) (T : Finset (Fin d)),
      creat a (fun X => if P then φ X else 0) T = if P then creat a φ T else 0 := by
    intro P _ a φ T; by_cases hP : P <;> simp [hP, creat]
  have step1 : annih i (creat k (creat l ψ)) =
      fun T => (if i = k then creat l ψ T else 0) - creat k (annih i (creat l ψ)) T :=
    funext fun T => hAC i k (creat l ψ) T
  rw [step1, hAnn_lin, hAnn_ite]
  have step2 : annih i (creat l ψ) =
      fun T => (if i = l then ψ T else 0) - creat l (annih i ψ) T :=
    funext fun T => hAC i l ψ T
  rw [step2, hAC j k]
  have step3 : annih j (creat l ψ) S = (if j = l then ψ S else 0) - creat l (annih j ψ) S :=
    hAC j l ψ S
  have step4 : annih j (fun T => (if i = l then ψ T else 0) - creat l (annih i ψ) T) =
      fun T => (if i = l then annih j ψ T else 0) -
        ((if j = l then annih i ψ T else 0) - creat l (annih j (annih i ψ)) T) :=
    funext fun T => by rw [hAnn_lin, hAnn_ite, hAC j l]
  rw [step3, step4, hCr_lin, hCr_ite, hCr_lin, hCr_ite]
  have hite_mul : ∀ (P : Prop) [Decidable P] (a : ℂ),
      (if P then a else 0) = (if P then (1 : ℂ) else 0) * a := by
    intro P _ a; by_cases hP : P <;> simp [hP]
  have hite_and : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P ∧ Q then (1 : ℂ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
    intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  rw [hite_and (i = k) (j = l), hite_and (i = l) (j = k),
      hite_mul (i = k) ((if j = l then ψ S else 0) - creat l (annih j ψ) S),
      hite_mul (j = l) (ψ S),
      hite_mul (j = k) ((if i = l then ψ S else 0) - creat l (annih i ψ) S),
      hite_mul (i = l) (ψ S),
      hite_mul (i = l) (creat k (annih j ψ) S),
      hite_mul (j = l) (creat k (annih i ψ) S),
      hite_mul (i = k) (creat l (annih j ψ) S),
      hite_mul (j = k) (creat l (annih i ψ) S)]
  ring

/-! ### Theorem 1.3(2): Exact Hodge-dual particle–hole identity -/

private theorem fockInner_self_eq_normSq {d : ℕ} (ψ : Fock d) :
    fockInner ψ ψ = (fockNormSq ψ : ℂ) := by
  unfold fockInner fockNormSq
  push_cast
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem jwSign_norm' {d : ℕ} (S : Finset (Fin d)) (i : Fin d) :
    ‖jwSign S i‖ = 1 := by
  unfold jwSign
  rw [norm_pow, norm_neg, norm_one, one_pow]

private theorem sum_occ_eq_N {d N : ℕ} (ψ : Fock d)
    (hunit : IsUnitState ψ) (hnpart : IsNParticle d N ψ) :
    ∑ i : Fin d, occ ψ i = (N : ℝ) := by
  have h1 : ∀ i : Fin d, occ ψ i = ∑ S : Finset (Fin d), if i ∈ S then ‖ψ S‖ ^ 2 else 0 := by
    intro i
    unfold occ fockNormSq annih
    have hA : (∑ S : Finset (Fin d), ‖if i ∈ S then (0 : ℂ) else jwSign S i * ψ (insert i S)‖ ^ 2) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => i ∉ S), ‖ψ (insert i S)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, jwSign_norm']
    rw [hA, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun S => insert i S) (fun T => T.erase i) ?_ ?_ ?_ ?_ ?_
    · intro S _; simp
    · intro T _; simp
    · intro S hS; exact Finset.erase_insert (Finset.mem_filter.mp hS).2
    · intro T hT; exact Finset.insert_erase (Finset.mem_filter.mp hT).2
    · intro S _; rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ S : Finset (Fin d),
      (∑ i : Fin d, if i ∈ S then ‖ψ S‖ ^ 2 else 0) = (N : ℝ) * ‖ψ S‖ ^ 2 := by
    intro S
    rw [← Finset.sum_filter]
    have hflt : Finset.univ.filter (fun i : Fin d => i ∈ S) = S := by ext i; simp
    rw [hflt, Finset.sum_const, nsmul_eq_mul]
    by_cases hc : S.card = N
    · rw [hc]
    · rw [hnpart S hc, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, mul_zero]
  simp_rw [h2, ← Finset.mul_sum]
  change (N : ℝ) * fockNormSq ψ = (N : ℝ)
  rw [hunit, mul_one]

private theorem sum_pij_eq {d N : ℕ} (ψ : Fock d)
    (hnpart : IsNParticle d N ψ) (i : Fin d) :
    ∑ j : Fin d, pij ψ i j = ((N : ℝ) - 1) * occ ψ i := by
  have h1 : ∀ j : Fin d, pij ψ i j =
      ∑ S : Finset (Fin d), if j ∈ S then ‖annih i ψ S‖ ^ 2 else 0 := by
    intro j
    unfold pij fockNormSq annih
    have hA : (∑ S : Finset (Fin d),
        ‖if j ∈ S then (0 : ℂ) else jwSign S j * (if i ∈ insert j S then 0 else jwSign (insert j S) i * ψ (insert i (insert j S)))‖ ^ 2) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => j ∉ S),
          ‖if i ∈ insert j S then (0 : ℂ) else jwSign (insert j S) i * ψ (insert i (insert j S))‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hj : j ∈ S
      · simp [hj]
      · by_cases hi : i ∈ insert j S <;> simp [hj, hi, jwSign_norm']
    rw [hA, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun S => insert j S) (fun T => T.erase j) ?_ ?_ ?_ ?_ ?_
    · intro S _; simp
    · intro T _; simp
    · intro S hS; exact Finset.erase_insert (Finset.mem_filter.mp hS).2
    · intro T hT; exact Finset.insert_erase (Finset.mem_filter.mp hT).2
    · intro S _; rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ S : Finset (Fin d),
      (∑ j : Fin d, if j ∈ S then ‖annih i ψ S‖ ^ 2 else 0) =
      ((N : ℝ) - 1) * ‖annih i ψ S‖ ^ 2 := by
    intro S
    rw [← Finset.sum_filter]
    have hflt : Finset.univ.filter (fun j : Fin d => j ∈ S) = S := by ext j; simp
    rw [hflt, Finset.sum_const, nsmul_eq_mul]
    by_cases hnz : annih i ψ S = 0
    · rw [hnz, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, mul_zero]
    · unfold annih at hnz
      have hiS : i ∉ S := by intro hi; simp [hi] at hnz
      have hins_card : (insert i S).card = N := by
        by_contra hne
        simp only [hiS, ↓reduceIte, hnpart (insert i S) hne, mul_zero, not_true_eq_false] at hnz
      rw [Finset.card_insert_of_notMem hiS] at hins_card
      have hSc : (S.card : ℝ) = (N : ℝ) - 1 := by
        have hN : (S.card : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hins_card
        linarith
      rw [hSc]
  simp_rw [h2, ← Finset.mul_sum]
  rfl

private theorem pij_self_zero {d : ℕ} (ψ : Fock d) (i : Fin d) :
    pij ψ i i = 0 := by
  unfold pij fockNormSq
  refine Finset.sum_eq_zero fun S _ => ?_
  have h := (c01_fock_car_slater_and_majtey_obstruction.1 d i i ψ S).1
  have h0 : annih i (annih i ψ) S = 0 := by linear_combination h / 2
  rw [h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]

private theorem hodge_particle_hole {d N : ℕ} (ψ : Fock d)
    (hNd : N ≤ d) (hunit : IsUnitState ψ) (hnpart : IsNParticle d N ψ)
    (hnat : IsNaturalBasis ψ) :
    (∀ i : Fin d, occ (hodgeStar ψ) i = 1 - occ ψ i) ∧
    Delta1 (d - N) (hodgeStar ψ) = Delta1 N ψ ∧
    (∀ i j : Fin d, i ≠ j → pij (hodgeStar ψ) i j = 1 - occ ψ i - occ ψ j + pij ψ i j) ∧
    D2 (d - N) (hodgeStar ψ) = D2 N ψ + ((d : ℝ) - 2 * (N : ℝ)) * Delta1 N ψ := by
  have hCAR := c01_fock_car_slater_and_majtey_obstruction.1 d
  have hAdj := c01_fock_car_slater_and_majtey_obstruction.2.1 d
  have hInner_conj : ∀ φ₁ φ₂ : Fock d, starRingEnd ℂ (fockInner φ₁ φ₂) = fockInner φ₂ φ₁ := by
    intro φ₁ φ₂; unfold fockInner; rw [map_sum]
    refine Finset.sum_congr rfl fun S _ => by
      rw [map_mul, RingHomCompTriple.comp_apply]; simp [mul_comm]
  have hAdj' : ∀ (i : Fin d) (φ₁ φ₂ : Fock d), fockInner (creat i φ₁) φ₂ = fockInner φ₁ (annih i φ₂) := by
    intro i φ₁ φ₂
    rw [← hInner_conj φ₂ (creat i φ₁), ← hAdj i φ₂ φ₁, hInner_conj]
  have hgamma1_star : ∀ i j : Fin d,
      gamma1 (hodgeStar ψ) i j = (if i = j then 1 else 0) - gamma1 ψ i j := by
    intro i j
    unfold gamma1
    rw [annih_hodgeStar, annih_hodgeStar, hodgeStar_inner, hAdj' i ψ (creat j ψ)]
    have hstep : annih i (creat j ψ) = fun S => (if i = j then ψ S else 0) - creat j (annih i ψ) S :=
      funext fun S => by have := (hCAR i j ψ S).2.2; linear_combination this
    rw [hstep]
    have hsplit : fockInner ψ (fun S => (if i = j then ψ S else 0) - creat j (annih i ψ) S) =
        (if i = j then fockInner ψ ψ else 0) - fockInner ψ (creat j (annih i ψ)) := by
      unfold fockInner
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      by_cases hij : i = j <;> simp [hij]
    rw [hsplit, fockInner_self_eq_normSq ψ, hunit, Complex.ofReal_one, ← hAdj j ψ (annih i ψ),
      map_sub]
    have hconj_ite : starRingEnd ℂ (if i = j then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
      split_ifs <;> simp
    rw [hconj_ite, hInner_conj]
  have hgamma1_diag : ∀ i : Fin d, gamma1 ψ i i = (occ ψ i : ℂ) := fun i => by
    unfold gamma1 occ; exact fockInner_self_eq_normSq (annih i ψ)
  have hocc_star : ∀ i : Fin d, occ (hodgeStar ψ) i = 1 - occ ψ i := by
    intro i
    have h1 : (occ (hodgeStar ψ) i : ℂ) = gamma1 (hodgeStar ψ) i i :=
      (fockInner_self_eq_normSq (annih i (hodgeStar ψ))).symm
    rw [hgamma1_star i i, hgamma1_diag i] at h1
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    simpa using hre
  have hnat_star : IsNaturalBasis (hodgeStar ψ) := by
    intro i j hij
    rw [hgamma1_star i j, hnat i j hij]
    simp [hij]
  have hP1_eq : P1 ψ = ∑ i : Fin d, (occ ψ i) ^ 2 := by
    unfold P1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hgamma1_diag i, Complex.norm_real, Real.norm_of_nonneg (by unfold occ fockNormSq; positivity)]
    · intro j _ hji; rw [hnat i j (Ne.symm hji), norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hP1_star_eq : P1 (hodgeStar ψ) = ∑ i : Fin d, (1 - occ ψ i) ^ 2 := by
    unfold P1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · have h1 : gamma1 (hodgeStar ψ) i i = ((1 - occ ψ i : ℝ) : ℂ) := by
        rw [hgamma1_star i i, hgamma1_diag i]; simp only [↓reduceIte]; push_cast; rfl
      rw [h1, Complex.norm_real]
      have hnn : 0 ≤ 1 - occ ψ i := by
        rw [← hocc_star i]; unfold occ fockNormSq; positivity
      rw [Real.norm_of_nonneg hnn]
    · intro j _ hji; rw [hnat_star i j (Ne.symm hji), norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsumx : ∑ i : Fin d, occ ψ i = (N : ℝ) := sum_occ_eq_N ψ hunit hnpart
  have hDelta_star : Delta1 (d - N) (hodgeStar ψ) = Delta1 N ψ := by
    unfold Delta1
    rw [hP1_star_eq, hP1_eq, Nat.cast_sub hNd]
    have hexp : (∑ i : Fin d, (1 - occ ψ i) ^ 2) =
        (d : ℝ) - 2 * (∑ i : Fin d, occ ψ i) + ∑ i : Fin d, occ ψ i ^ 2 := by
      have hpt : ∀ i : Fin d, (1 - occ ψ i) ^ 2 = 1 - 2 * occ ψ i + occ ψ i ^ 2 := fun i => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    rw [hexp, hsumx]
    ring
  have hHmat_star : ∀ i j k l : Fin d,
      Hmat (hodgeStar ψ) (i, j) (k, l) =
        ((if i = k ∧ j = l then (1 : ℂ) else 0) - (if i = l ∧ j = k then 1 else 0)) *
          ((1 - occ ψ i - occ ψ j : ℝ) : ℂ) +
        Hmat ψ (i, j) (k, l) := by
    intro i j k l
    unfold Hmat
    dsimp only
    rw [annih_hodgeStar, annih_hodgeStar, annih_hodgeStar, annih_hodgeStar, hodgeStar_inner]
    rw [hAdj' j _ _, hAdj' i _ _]
    have h4 : annih i (annih j (creat l (creat k ψ))) =
        fun S =>
          ((if j = l ∧ i = k then (1 : ℂ) else 0) - (if j = k ∧ i = l then 1 else 0)) * ψ S
          - (if j = l then creat k (annih i ψ) S else 0)
          - (if i = k then creat l (annih j ψ) S else 0)
          + (if j = k then creat l (annih i ψ) S else 0)
          + (if i = l then creat k (annih j ψ) S else 0)
          + creat l (creat k (annih i (annih j ψ))) S :=
      funext fun S => car_normal_order_4 j i l k ψ S
    rw [h4]
    have hinner_add : ∀ f g : Fock d, fockInner ψ (fun S => f S + g S) = fockInner ψ f + fockInner ψ g := by
      intro f g; unfold fockInner; simp_rw [mul_add, Finset.sum_add_distrib]
    have hinner_sub : ∀ f g : Fock d, fockInner ψ (fun S => f S - g S) = fockInner ψ f - fockInner ψ g := by
      intro f g; unfold fockInner; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hinner_const : ∀ c : ℂ, fockInner ψ (fun S => c * ψ S) = c := by
      intro c
      have : fockInner ψ (fun S => c * ψ S) = c * fockInner ψ ψ := by
        unfold fockInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
      rw [this, fockInner_self_eq_normSq ψ, hunit, Complex.ofReal_one, mul_one]
    have hinner_ite : ∀ (P : Prop) [Decidable P] (f : Fock d),
        fockInner ψ (fun S => if P then f S else 0) = if P then fockInner ψ f else 0 := by
      intro P _ f; by_cases hP : P <;> simp [hP, fockInner]
    have h1b : ∀ a b : Fin d, fockInner ψ (creat a (annih b ψ)) = gamma1 ψ a b := fun a b => by
      rw [← hAdj a ψ (annih b ψ)]; rfl
    have h2b : fockInner ψ (creat l (creat k (annih i (annih j ψ)))) =
        fockInner (annih k (annih l ψ)) (annih i (annih j ψ)) := by
      rw [← hAdj l ψ _, ← hAdj k (annih l ψ) _]
    rw [hinner_add, hinner_add, hinner_add, hinner_sub, hinner_sub, hinner_const,
      hinner_ite, hinner_ite, hinner_ite, hinner_ite, h1b, h1b, h1b, h1b, h2b]
    have hconj_H : starRingEnd ℂ (fockInner (annih k (annih l ψ)) (annih i (annih j ψ))) =
        fockInner (annih j (annih i ψ)) (annih l (annih k ψ)) := by
      have hswap1 : ∀ S, annih i (annih j ψ) S = -annih j (annih i ψ) S := fun S => by
        have := (hCAR i j ψ S).1; linear_combination this
      have hswap2 : ∀ S, annih k (annih l ψ) S = -annih l (annih k ψ) S := fun S => by
        have := (hCAR k l ψ S).1; linear_combination this
      unfold fockInner
      rw [map_sum]
      refine Finset.sum_congr rfl fun S _ => by
        rw [hswap1 S, hswap2 S]
        simp only [map_mul, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
    simp only [map_add, map_sub, hconj_H]
    have hcg : ∀ a b : Fin d, starRingEnd ℂ (gamma1 ψ a b) = if a = b then (occ ψ a : ℂ) else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, hgamma1_diag a, Complex.conj_ofReal]
      · simp only [hab, ↓reduceIte, hnat a b hab, map_zero]
    have hci : ∀ (P : Prop) [Decidable P] (z : ℂ),
        starRingEnd ℂ (if P then z else 0) = if P then starRingEnd ℂ z else 0 := by
      intro P _ z; split_ifs <;> simp
    rw [hci, hci, hci, hci, hci, hci, map_one, hcg, hcg, hcg, hcg]
    have hkill : ∀ a b c e : Fin d, ¬(a = b ∧ c = e) →
        (if a = b then if c = e then (occ ψ c : ℂ) else 0 else 0) = 0 := by
      intro a b c e hne
      by_cases h1 : a = b
      · have h2 : c ≠ e := fun h => hne ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    by_cases h1 : i = k ∧ j = l
    · rcases h1 with ⟨rfl, rfl⟩
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, Ne.symm hij, and_self, ↓reduceIte, sub_zero, one_mul,
          add_zero, Complex.ofReal_sub, Complex.ofReal_one]
    · by_cases h2 : i = l ∧ j = k
      · rcases h2 with ⟨rfl, rfl⟩
        by_cases hij : i = j
        · subst hij; simp
        · simp only [hij, Ne.symm hij, and_self, ↓reduceIte, zero_sub,
            sub_zero, neg_one_mul, Complex.ofReal_sub, Complex.ofReal_one]
          ring
      · have h1' : ¬(j = l ∧ i = k) := fun h => h1 ⟨h.2, h.1⟩
        have h2' : ¬(j = k ∧ i = l) := fun h => h2 ⟨h.2, h.1⟩
        have ht1 := hkill j l k i (fun h => h1 ⟨h.2.symm, h.1⟩)
        have ht2 := hkill i k l j (fun h => h1 ⟨h.1, h.2.symm⟩)
        have ht3 := hkill j k l i (fun h => h2 ⟨h.2.symm, h.1⟩)
        have ht4 := hkill i l k j (fun h => h2 ⟨h.1, h.2.symm⟩)
        simp only [h1, h2, h1', h2', ht1, ht2, ht3, ht4, ↓reduceIte, sub_self, zero_mul,
          add_zero, zero_add]
  have hpij_star : ∀ i j : Fin d, i ≠ j →
      pij (hodgeStar ψ) i j = 1 - occ ψ i - occ ψ j + pij ψ i j := by
    intro i j hij
    have h1 : (pij (hodgeStar ψ) i j : ℂ) = Hmat (hodgeStar ψ) (i, j) (i, j) :=
      (fockInner_self_eq_normSq (annih j (annih i (hodgeStar ψ)))).symm
    have h2 : (pij ψ i j : ℂ) = Hmat ψ (i, j) (i, j) :=
      (fockInner_self_eq_normSq (annih j (annih i ψ))).symm
    rw [hHmat_star i j i j, ← h2] at h1
    simp only [hij, hij.symm, and_self, ↓reduceIte, sub_zero, one_mul] at h1
    have hre := congrArg Complex.re h1
    simpa using hre
  have hD2_star : D2 (d - N) (hodgeStar ψ) = D2 N ψ + ((d : ℝ) - 2 * (N : ℝ)) * Delta1 N ψ := by
    have hdiff_P2 : P2 (hodgeStar ψ) - P2 ψ =
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then (1 - occ ψ i - occ ψ j) * (1 - occ ψ i - occ ψ j + 2 * pij ψ i j) else 0 := by
      unfold P2
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hrow : ∀ p : Fin d × Fin d,
          (∑ q : Fin d × Fin d, ‖Hmat (hodgeStar ψ) p q‖ ^ 2) -
          (∑ q : Fin d × Fin d, ‖Hmat ψ p q‖ ^ 2) =
          if p.1 ≠ p.2 then
            2 * ((1 - occ ψ p.1 - occ ψ p.2) * (1 - occ ψ p.1 - occ ψ p.2 + 2 * pij ψ p.1 p.2))
          else 0 := by
        intro ⟨i, j⟩
        rw [← Finset.sum_sub_distrib]
        by_cases hij : i = j
        · subst hij
          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          refine Finset.sum_eq_zero fun ⟨k, l⟩ _ => ?_
          rw [hHmat_star i i k l]
          have : (if i = k ∧ i = l then (1 : ℂ) else 0) - (if i = l ∧ i = k then 1 else 0) = 0 := by
            by_cases h1 : i = k <;> by_cases h2 : i = l <;> simp [h1, h2]
          rw [this, zero_mul, zero_add, sub_self]
        · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
          have hsub : (∑ q : Fin d × Fin d,
              (‖Hmat (hodgeStar ψ) (i, j) q‖ ^ 2 - ‖Hmat ψ (i, j) q‖ ^ 2)) =
              ∑ q ∈ ({(i, j), (j, i)} : Finset (Fin d × Fin d)),
                (‖Hmat (hodgeStar ψ) (i, j) q‖ ^ 2 - ‖Hmat ψ (i, j) q‖ ^ 2) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun ⟨k, l⟩ _ hnot => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
            rw [hHmat_star i j k l]
            have h1 : ¬(i = k ∧ j = l) := fun h => hnot.1 ⟨h.1.symm, h.2.symm⟩
            have h2 : ¬(i = l ∧ j = k) := fun h => hnot.2 ⟨h.2.symm, h.1.symm⟩
            simp [h1, h2]
          rw [hsub, Finset.sum_pair (by intro h; exact hij (Prod.mk.inj h).1)]
          have hdiag_norm : ‖Hmat (hodgeStar ψ) (i, j) (i, j)‖ ^ 2 - ‖Hmat ψ (i, j) (i, j)‖ ^ 2 =
              (1 - occ ψ i - occ ψ j) * (1 - occ ψ i - occ ψ j + 2 * pij ψ i j) := by
            have hA : Hmat (hodgeStar ψ) (i, j) (i, j) = ((pij (hodgeStar ψ) i j : ℝ) : ℂ) :=
              fockInner_self_eq_normSq _
            have hB : Hmat ψ (i, j) (i, j) = ((pij ψ i j : ℝ) : ℂ) :=
              fockInner_self_eq_normSq _
            rw [hA, hB, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by unfold pij fockNormSq; positivity),
              Real.norm_of_nonneg (by unfold pij fockNormSq; positivity),
              hpij_star i j hij]
            ring
          have hswap_norm : ‖Hmat (hodgeStar ψ) (i, j) (j, i)‖ ^ 2 - ‖Hmat ψ (i, j) (j, i)‖ ^ 2 =
              (1 - occ ψ i - occ ψ j) * (1 - occ ψ i - occ ψ j + 2 * pij ψ i j) := by
            have hneg : ∀ φ : Fock d, Hmat φ (i, j) (j, i) = -Hmat φ (i, j) (i, j) := by
              intro φ; unfold Hmat fockInner
              have hfun : ∀ S, annih i (annih j φ) S = -annih j (annih i φ) S := fun S => by
                have := (hCAR i j φ S).1; linear_combination this
              simp_rw [hfun, mul_neg, Finset.sum_neg_distrib]
            rw [hneg (hodgeStar ψ), hneg ψ, norm_neg, norm_neg]
            exact hdiag_norm
          rw [hdiag_norm, hswap_norm]; ring
      simp_rw [hrow]
      rw [Fintype.sum_prod_type]
      have h2 : (∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then 2 * ((1 - occ ψ i - occ ψ j) * (1 - occ ψ i - occ ψ j + 2 * pij ψ i j)) else 0) =
          2 * ∑ i : Fin d, ∑ j : Fin d,
            if i ≠ j then (1 - occ ψ i - occ ψ j) * (1 - occ ψ i - occ ψ j + 2 * pij ψ i j) else 0 := by
        symm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [h2]; ring
    have heval : (∑ i : Fin d, ∑ j : Fin d,
        if i ≠ j then (1 - occ ψ i - occ ψ j) * (1 - occ ψ i - occ ψ j + 2 * pij ψ i j) else 0) =
        ((d : ℝ) - (N : ℝ)) * ((d : ℝ) - (N : ℝ) - 1) - (N : ℝ) * ((N : ℝ) - 1) -
          2 * ((d : ℝ) - 2 * (N : ℝ)) * ((N : ℝ) - P1 ψ) := by
      have hfull : (∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then (1 - occ ψ i - occ ψ j) * (1 - occ ψ i - occ ψ j + 2 * pij ψ i j) else 0) =
          (∑ i : Fin d, ∑ j : Fin d,
            (1 - occ ψ i - occ ψ j) * (1 - occ ψ i - occ ψ j + 2 * pij ψ i j)) -
          (∑ i : Fin d, (1 - 2 * occ ψ i) ^ 2) := by
        have hrow : ∀ i : Fin d,
            (∑ j : Fin d, if i ≠ j then (1 - occ ψ i - occ ψ j) * (1 - occ ψ i - occ ψ j + 2 * pij ψ i j) else 0) =
            (∑ j : Fin d, (1 - occ ψ i - occ ψ j) * (1 - occ ψ i - occ ψ j + 2 * pij ψ i j)) -
            (1 - 2 * occ ψ i) ^ 2 := by
          intro i
          have h1 : ∀ j : Fin d,
              (if i ≠ j then (1 - occ ψ i - occ ψ j) * (1 - occ ψ i - occ ψ j + 2 * pij ψ i j) else 0) =
              (1 - occ ψ i - occ ψ j) * (1 - occ ψ i - occ ψ j + 2 * pij ψ i j) -
              if j = i then (1 - occ ψ i - occ ψ j) * (1 - occ ψ i - occ ψ j + 2 * pij ψ i j) else 0 := by
            intro j; by_cases hij : i = j <;> simp [hij, eq_comm]
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
          simp only [↓reduceIte, pij_self_zero]
          ring
        simp_rw [hrow, Finset.sum_sub_distrib]
      rw [hfull]
      have hpij_sym : ∀ i j : Fin d, pij ψ i j = pij ψ j i := by
        intro i j; unfold pij fockNormSq
        refine Finset.sum_congr rfl fun S _ => ?_
        have := (hCAR j i ψ S).1
        have hneg : annih j (annih i ψ) S = -annih i (annih j ψ) S := by linear_combination this
        rw [hneg, norm_neg]
      have hterm_exp : ∀ i j : Fin d,
          (1 - occ ψ i - occ ψ j) * (1 - occ ψ i - occ ψ j + 2 * pij ψ i j) =
          1 - 2 * occ ψ i - 2 * occ ψ j + occ ψ i ^ 2 + occ ψ j ^ 2 + 2 * (occ ψ i * occ ψ j) +
          2 * pij ψ i j - 2 * (occ ψ i * pij ψ i j) - 2 * (occ ψ j * pij ψ i j) := fun i j => by ring
      have hs_x : ∑ i : Fin d, occ ψ i = (N : ℝ) := hsumx
      have hs_x2 : ∑ i : Fin d, occ ψ i ^ 2 = P1 ψ := hP1_eq.symm
      have hs_p : ∑ i : Fin d, ∑ j : Fin d, pij ψ i j = ((N : ℝ) - 1) * (N : ℝ) := by
        simp_rw [sum_pij_eq ψ hnpart, ← Finset.mul_sum, hs_x]
      have hs_xp : ∑ i : Fin d, ∑ j : Fin d, occ ψ i * pij ψ i j = ((N : ℝ) - 1) * P1 ψ := by
        simp_rw [← Finset.mul_sum, sum_pij_eq ψ hnpart]
        have : ∀ i : Fin d, occ ψ i * (((N : ℝ) - 1) * occ ψ i) = ((N : ℝ) - 1) * occ ψ i ^ 2 :=
          fun i => by ring
        simp_rw [this, ← Finset.mul_sum, hs_x2]
      have hs_yp : ∑ i : Fin d, ∑ j : Fin d, occ ψ j * pij ψ i j = ((N : ℝ) - 1) * P1 ψ := by
        rw [Finset.sum_comm]
        have : ∀ j i : Fin d, occ ψ j * pij ψ i j = occ ψ j * pij ψ j i := fun j i => by rw [hpij_sym]
        simp_rw [this]
        exact hs_xp
      have hs_xx : ∑ i : Fin d, ∑ j : Fin d, occ ψ i * occ ψ j = (N : ℝ) ^ 2 := by
        simp_rw [← Finset.mul_sum, hs_x, ← Finset.sum_mul, hs_x]; ring
      have hs_diag : ∑ i : Fin d, (1 - 2 * occ ψ i) ^ 2 = (d : ℝ) - 4 * (N : ℝ) + 4 * P1 ψ := by
        have h1 : ∀ i : Fin d, (1 - 2 * occ ψ i) ^ 2 = 1 - 4 * occ ψ i + 4 * occ ψ i ^ 2 :=
          fun i => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs_x, hs_x2]
        simp
      have hs_main : (∑ i : Fin d, ∑ j : Fin d,
          (1 - occ ψ i - occ ψ j) * (1 - occ ψ i - occ ψ j + 2 * pij ψ i j)) =
          (d : ℝ) ^ 2 - 4 * (d : ℝ) * (N : ℝ) + 2 * (d : ℝ) * P1 ψ + 2 * (N : ℝ) ^ 2 +
            2 * ((N : ℝ) - 1) * (N : ℝ) - 4 * ((N : ℝ) - 1) * P1 ψ := by
        simp_rw [hterm_exp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h1 : (∑ _i : Fin d, ∑ _j : Fin d, (1 : ℝ)) = (d : ℝ) ^ 2 := by simp; ring
        have h2 : (∑ i : Fin d, ∑ _j : Fin d, 2 * occ ψ i) = 2 * (d : ℝ) * (N : ℝ) := by
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : ∀ i : Fin d, (d : ℝ) * (2 * occ ψ i) = (2 * (d : ℝ)) * occ ψ i := fun i => by ring
          simp_rw [this, ← Finset.mul_sum, hs_x]
        have h3 : (∑ _i : Fin d, ∑ j : Fin d, 2 * occ ψ j) = 2 * (d : ℝ) * (N : ℝ) := by
          simp_rw [← Finset.mul_sum, hs_x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
        have h4 : (∑ i : Fin d, ∑ _j : Fin d, occ ψ i ^ 2) = (d : ℝ) * P1 ψ := by
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum, hs_x2]
        have h5 : (∑ _i : Fin d, ∑ j : Fin d, occ ψ j ^ 2) = (d : ℝ) * P1 ψ := by
          simp_rw [hs_x2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h6 : (∑ i : Fin d, ∑ j : Fin d, 2 * (occ ψ i * occ ψ j)) = 2 * (N : ℝ) ^ 2 := by
          have : (∑ i : Fin d, ∑ j : Fin d, 2 * (occ ψ i * occ ψ j)) =
              2 * ∑ i : Fin d, ∑ j : Fin d, occ ψ i * occ ψ j := by
            symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
          rw [this, hs_xx]
        have h7 : (∑ i : Fin d, ∑ j : Fin d, 2 * pij ψ i j) = 2 * (((N : ℝ) - 1) * (N : ℝ)) := by
          have : (∑ i : Fin d, ∑ j : Fin d, 2 * pij ψ i j) =
              2 * ∑ i : Fin d, ∑ j : Fin d, pij ψ i j := by
            symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
          rw [this, hs_p]
        have h8 : (∑ i : Fin d, ∑ j : Fin d, 2 * (occ ψ i * pij ψ i j)) =
            2 * (((N : ℝ) - 1) * P1 ψ) := by
          have : (∑ i : Fin d, ∑ j : Fin d, 2 * (occ ψ i * pij ψ i j)) =
              2 * ∑ i : Fin d, ∑ j : Fin d, occ ψ i * pij ψ i j := by
            symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
          rw [this, hs_xp]
        have h9 : (∑ i : Fin d, ∑ j : Fin d, 2 * (occ ψ j * pij ψ i j)) =
            2 * (((N : ℝ) - 1) * P1 ψ) := by
          have : (∑ i : Fin d, ∑ j : Fin d, 2 * (occ ψ j * pij ψ i j)) =
              2 * ∑ i : Fin d, ∑ j : Fin d, occ ψ j * pij ψ i j := by
            symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
          rw [this, hs_yp]
        rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
        ring
      rw [hs_main, hs_diag]
      ring
    have hch_real : ∀ n : ℕ, (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      intro n
      rw [Nat.choose_two_right]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · have h2 : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
        have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 = ((n * (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel h2
        rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one] at hcast
        linarith
    unfold D2 Delta1
    rw [hch_real (d - N), hch_real N, Nat.cast_sub hNd]
    rw [heval] at hdiff_P2
    linarith
  exact ⟨hocc_star, hDelta_star, hpij_star, hD2_star⟩

/-! ### Open Question 7.3: Disjoint-Slater cumulant saturation witness (`N ≥ 3`) -/

private theorem disjoint_slater_witness {N : ℕ} (hN : 3 ≤ N) :
    IsUnitState (disjointSlaterSuperpos N) ∧
    IsNParticle (2 * N) N (disjointSlaterSuperpos N) ∧
    (∀ i j : Fin (2 * N),
      gamma1 (disjointSlaterSuperpos N) i j = if i = j then (1 / 2 : ℂ) else 0) ∧
    Delta1 N (disjointSlaterSuperpos N) = (N : ℝ) / 2 ∧
    Lcum (disjointSlaterSuperpos N) = (1 / 4 : ℝ) * (Nat.choose (2 * N) 2 : ℝ) ∧
    Lcum (disjointSlaterSuperpos N) / Delta1 N (disjointSlaterSuperpos N) = (N : ℝ) - 1 / 2 := by
  have hLcard : (leftBlock N).card = N := by
    unfold leftBlock
    have h1 : Finset.univ.filter (fun i : Fin (2 * N) => i.val < N) =
        (Finset.range N).attach.image (fun m => ⟨m.val, by have := Finset.mem_range.mp m.2; omega⟩) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      constructor
      · intro hx; exact ⟨x.val, Finset.mem_range.mpr hx, rfl⟩
      · rintro ⟨m, hm, rfl⟩; exact Finset.mem_range.mp hm
    rw [h1, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  have hRcard : (rightBlock N).card = N := by
    unfold rightBlock
    have h1 : Finset.univ.filter (fun i : Fin (2 * N) => N ≤ i.val) =
        (Finset.range N).attach.image (fun m => ⟨N + m.val, by have := Finset.mem_range.mp m.2; omega⟩) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      constructor
      · intro hx
        refine ⟨x.val - N, Finset.mem_range.mpr (by omega), ?_⟩
        ext; simp; omega
      · rintro ⟨m, hm, rfl⟩; simp
    rw [h1, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro a b hab
      have hval := congrArg Fin.val hab
      simp only at hval
      exact Subtype.ext (by omega)
  have hdisj : Disjoint (leftBlock N) (rightBlock N) := by
    rw [Finset.disjoint_left]; intro x hxL hxR
    unfold leftBlock at hxL; unfold rightBlock at hxR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxL hxR
    omega
  have hLR_ne : leftBlock N ≠ rightBlock N := by
    intro h
    have hcard : (leftBlock N).card = 0 := by
      have : leftBlock N ∩ rightBlock N = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
      rw [← h, Finset.inter_self] at this
      rw [this]; simp
    omega
  have hmem_LR : ∀ i : Fin (2 * N), (i ∈ leftBlock N ↔ i.val < N) ∧ (i ∈ rightBlock N ↔ N ≤ i.val) := by
    intro i; unfold leftBlock rightBlock; simp
  have hdecomp : ∀ S : Finset (Fin (2 * N)),
      disjointSlaterSuperpos N S =
        (1 / (Real.sqrt 2 : ℂ)) * (slaterState (leftBlock N) S + slaterState (rightBlock N) S) := by
    intro S
    unfold disjointSlaterSuperpos slaterState
    by_cases hL : S = leftBlock N
    · subst hL; simp [hLR_ne]
    · by_cases hR : S = rightBlock N
      · subst hR; simp [hLR_ne.symm]
      · simp [hL, hR]
  have hunit : IsUnitState (disjointSlaterSuperpos N) := by
    unfold IsUnitState fockNormSq disjointSlaterSuperpos
    have hsub : (∑ S : Finset (Fin (2 * N)),
        ‖if S = leftBlock N ∨ S = rightBlock N then (1 / (Real.sqrt 2 : ℂ)) else 0‖ ^ 2) =
        ∑ S ∈ ({leftBlock N, rightBlock N} : Finset (Finset (Fin (2 * N)))),
          ‖if S = leftBlock N ∨ S = rightBlock N then (1 / (Real.sqrt 2 : ℂ)) else 0‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [hnot.1, hnot.2]
    rw [hsub, Finset.sum_pair hLR_ne]
    simp only [true_or, or_true, ↓reduceIte]
    have hnorm : ‖(1 / (Real.sqrt 2 : ℂ))‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [hnorm]; norm_num
  have hnpart : IsNParticle (2 * N) N (disjointSlaterSuperpos N) := by
    intro S hcard
    unfold disjointSlaterSuperpos
    have hne : ¬(S = leftBlock N ∨ S = rightBlock N) := by
      rintro (rfl | rfl)
      · exact hcard hLcard
      · exact hcard hRcard
    simp [hne]
  have hann1 : ∀ i : Fin (2 * N), ∀ S,
      annih i (disjointSlaterSuperpos N) S =
        (1 / (Real.sqrt 2 : ℂ)) *
          (annih i (slaterState (leftBlock N)) S + annih i (slaterState (rightBlock N)) S) := by
    intro i S
    unfold annih
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, ↓reduceIte, hdecomp]
      ring
  have hann2 : ∀ i j : Fin (2 * N), ∀ S,
      annih j (annih i (disjointSlaterSuperpos N)) S =
        (1 / (Real.sqrt 2 : ℂ)) *
          (annih j (annih i (slaterState (leftBlock N))) S +
           annih j (annih i (slaterState (rightBlock N))) S) := by
    intro i j S
    change (if j ∈ S then 0 else jwSign S j * annih i (disjointSlaterSuperpos N) (insert j S)) =
      (1 / (Real.sqrt 2 : ℂ)) *
        ((if j ∈ S then 0 else jwSign S j * annih i (slaterState (leftBlock N)) (insert j S)) +
         (if j ∈ S then 0 else jwSign S j * annih i (slaterState (rightBlock N)) (insert j S)))
    by_cases hj : j ∈ S
    · simp [hj]
    · simp only [hj, ↓reduceIte, hann1]
      ring
  have hcross1 : ∀ i j : Fin (2 * N), ∀ S,
      annih i (slaterState (leftBlock N)) S * annih j (slaterState (rightBlock N)) S = 0 := by
    intro i j S
    by_contra hnz
    have hLnz : annih i (slaterState (leftBlock N)) S ≠ 0 := left_ne_zero_of_mul hnz
    have hRnz : annih j (slaterState (rightBlock N)) S ≠ 0 := right_ne_zero_of_mul hnz
    unfold annih slaterState at hLnz hRnz
    have hSL : insert i S = leftBlock N := by
      by_contra h; split_ifs at hLnz <;> simp_all
    have hSR : insert j S = rightBlock N := by
      by_contra h; split_ifs at hRnz <;> simp_all
    have hScard : S.card ≥ 2 := by
      have hcardN : (insert i S).card = N := hSL ▸ hLcard
      have : (insert i S).card ≤ S.card + 1 := Finset.card_insert_le i S
      omega
    rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hdisj
      (hSL ▸ Finset.mem_insert_of_mem hx) (hSR ▸ Finset.mem_insert_of_mem hx)
  have hcross2 : ∀ i j k l : Fin (2 * N), ∀ S,
      annih j (annih i (slaterState (leftBlock N))) S *
      annih l (annih k (slaterState (rightBlock N))) S = 0 := by
    intro i j k l S
    by_contra hnz
    have hLnz : annih j (annih i (slaterState (leftBlock N))) S ≠ 0 := left_ne_zero_of_mul hnz
    have hRnz : annih l (annih k (slaterState (rightBlock N))) S ≠ 0 := right_ne_zero_of_mul hnz
    unfold annih slaterState at hLnz hRnz
    have hSL : insert i (insert j S) = leftBlock N := by
      by_contra h; split_ifs at hLnz <;> simp_all
    have hSR : insert k (insert l S) = rightBlock N := by
      by_contra h; split_ifs at hRnz <;> simp_all
    have hScard : S.card ≥ 1 := by
      have hcardN : (insert i (insert j S)).card = N := hSL ▸ hLcard
      have h1 : (insert i (insert j S)).card ≤ (insert j S).card + 1 := Finset.card_insert_le _ _
      have h2 : (insert j S).card ≤ S.card + 1 := Finset.card_insert_le _ _
      omega
    rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hdisj
      (hSL ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
      (hSR ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
  have hsq2 : starRingEnd ℂ (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    simp only [map_div₀, map_one, Complex.conj_ofReal]
    rw [div_mul_div_comm, one_mul, hsq]
  have hgamma1 : ∀ i j : Fin (2 * N),
      gamma1 (disjointSlaterSuperpos N) i j = if i = j then (1 / 2 : ℂ) else 0 := by
    intro i j
    have hsplit : gamma1 (disjointSlaterSuperpos N) i j =
        (1 / 2 : ℂ) * (gamma1 (slaterState (leftBlock N)) i j + gamma1 (slaterState (rightBlock N)) i j) := by
      unfold gamma1 fockInner
      simp_rw [hann1]
      have hpt : ∀ S,
          starRingEnd ℂ ((1 / (Real.sqrt 2 : ℂ)) *
            (annih i (slaterState (leftBlock N)) S + annih i (slaterState (rightBlock N)) S)) *
          ((1 / (Real.sqrt 2 : ℂ)) *
            (annih j (slaterState (leftBlock N)) S + annih j (slaterState (rightBlock N)) S)) =
          (1 / 2 : ℂ) *
            (starRingEnd ℂ (annih i (slaterState (leftBlock N)) S) * annih j (slaterState (leftBlock N)) S +
             starRingEnd ℂ (annih i (slaterState (rightBlock N)) S) * annih j (slaterState (rightBlock N)) S) := by
        intro S
        have hc1 : starRingEnd ℂ (annih i (slaterState (leftBlock N)) S) *
            annih j (slaterState (rightBlock N)) S = 0 := by
          rcases mul_eq_zero.mp (hcross1 i j S) with h | h
          · simp [h]
          · simp [h]
        have hc2 : starRingEnd ℂ (annih i (slaterState (rightBlock N)) S) *
            annih j (slaterState (leftBlock N)) S = 0 := by
          rcases mul_eq_zero.mp (hcross1 j i S) with h | h
          · simp [h]
          · simp [h]
        rw [map_mul, map_add]
        have hrew : (starRingEnd ℂ (1 / (Real.sqrt 2 : ℂ)) *
              (starRingEnd ℂ (annih i (slaterState (leftBlock N)) S) +
               starRingEnd ℂ (annih i (slaterState (rightBlock N)) S))) *
            ((1 / (Real.sqrt 2 : ℂ)) *
              (annih j (slaterState (leftBlock N)) S + annih j (slaterState (rightBlock N)) S)) =
            (starRingEnd ℂ (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) *
              (starRingEnd ℂ (annih i (slaterState (leftBlock N)) S) * annih j (slaterState (leftBlock N)) S +
               starRingEnd ℂ (annih i (slaterState (rightBlock N)) S) * annih j (slaterState (rightBlock N)) S +
               starRingEnd ℂ (annih i (slaterState (leftBlock N)) S) * annih j (slaterState (rightBlock N)) S +
               starRingEnd ℂ (annih i (slaterState (rightBlock N)) S) * annih j (slaterState (leftBlock N)) S) := by
          ring
        rw [hrew, hsq2, hc1, hc2, add_zero, add_zero]
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hsplit]
    have hg1_slater : ∀ (B : Finset (Fin (2 * N))),
        gamma1 (slaterState B) i j = if i = j ∧ i ∈ B then 1 else 0 := by
      intro B
      by_cases hij : i = j
      · subst hij
        have h1 : gamma1 (slaterState B) i i = (occ (slaterState B) i : ℂ) :=
          fockInner_self_eq_normSq _
        have h2 := (c01_fock_car_slater_and_majtey_obstruction.2.2.1 (2 * N) B).2.2.1 i
        rw [h1, h2]
        by_cases hiB : i ∈ B <;> simp [hiB]
      · simp only [hij, false_and, ↓reduceIte]
        unfold gamma1 fockInner
        refine Finset.sum_eq_zero fun S _ => ?_
        unfold annih slaterState
        by_cases hiS : i ∈ S
        · simp [hiS]
        · by_cases hjS : j ∈ S
          · simp [hjS]
          · by_cases h1 : insert i S = B
            · have h2 : insert j S ≠ B := by
                intro h2
                have hiB : i ∈ insert j S := h2.symm ▸ (h1 ▸ Finset.mem_insert_self i S)
                rcases Finset.mem_insert.mp hiB with rfl | hiS'
                · exact hij rfl
                · exact hiS hiS'
              simp [hiS, hjS, h1, h2]
            · simp [hiS, h1]
    rw [hg1_slater (leftBlock N), hg1_slater (rightBlock N)]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i.val < N
      · have hL : i ∈ leftBlock N := (hmem_LR i).1.mpr hi
        have hR : i ∉ rightBlock N := by rw [(hmem_LR i).2]; omega
        simp [hL, hR]
      · have hL : i ∉ leftBlock N := by rw [(hmem_LR i).1]; omega
        have hR : i ∈ rightBlock N := (hmem_LR i).2.mpr (by omega)
        simp [hL, hR]
    · simp [hij]
  have hDelta1 : Delta1 N (disjointSlaterSuperpos N) = (N : ℝ) / 2 := by
    unfold Delta1 P1
    simp_rw [hgamma1]
    have hrow : ∀ i : Fin (2 * N),
        (∑ j : Fin (2 * N), ‖if i = j then (1 / 2 : ℂ) else 0‖ ^ 2) = (1 / 4 : ℝ) := by
      intro i
      rw [Finset.sum_eq_single i]
      · norm_num
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hHmat_split : ∀ p q : Fin (2 * N) × Fin (2 * N),
      Hmat (disjointSlaterSuperpos N) p q =
        (1 / 2 : ℂ) * (Hmat (slaterState (leftBlock N)) p q + Hmat (slaterState (rightBlock N)) p q) := by
    intro ⟨i, j⟩ ⟨k, l⟩
    unfold Hmat fockInner
    simp_rw [hann2]
    have hpt : ∀ S,
        starRingEnd ℂ ((1 / (Real.sqrt 2 : ℂ)) *
          (annih j (annih i (slaterState (leftBlock N))) S +
           annih j (annih i (slaterState (rightBlock N))) S)) *
        ((1 / (Real.sqrt 2 : ℂ)) *
          (annih l (annih k (slaterState (leftBlock N))) S +
           annih l (annih k (slaterState (rightBlock N))) S)) =
        (1 / 2 : ℂ) *
          (starRingEnd ℂ (annih j (annih i (slaterState (leftBlock N))) S) *
             annih l (annih k (slaterState (leftBlock N))) S +
           starRingEnd ℂ (annih j (annih i (slaterState (rightBlock N))) S) *
             annih l (annih k (slaterState (rightBlock N))) S) := by
      intro S
      have hc1 : starRingEnd ℂ (annih j (annih i (slaterState (leftBlock N))) S) *
          annih l (annih k (slaterState (rightBlock N))) S = 0 := by
        rcases mul_eq_zero.mp (hcross2 i j k l S) with h | h <;> simp [h]
      have hc2 : starRingEnd ℂ (annih j (annih i (slaterState (rightBlock N))) S) *
          annih l (annih k (slaterState (leftBlock N))) S = 0 := by
        rcases mul_eq_zero.mp (hcross2 k l i j S) with h | h <;> simp [h]
      rw [map_mul, map_add]
      have hrew : (starRingEnd ℂ (1 / (Real.sqrt 2 : ℂ)) *
            (starRingEnd ℂ (annih j (annih i (slaterState (leftBlock N))) S) +
             starRingEnd ℂ (annih j (annih i (slaterState (rightBlock N))) S))) *
          ((1 / (Real.sqrt 2 : ℂ)) *
            (annih l (annih k (slaterState (leftBlock N))) S +
             annih l (annih k (slaterState (rightBlock N))) S)) =
          (starRingEnd ℂ (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) *
            (starRingEnd ℂ (annih j (annih i (slaterState (leftBlock N))) S) *
               annih l (annih k (slaterState (leftBlock N))) S +
             starRingEnd ℂ (annih j (annih i (slaterState (rightBlock N))) S) *
               annih l (annih k (slaterState (rightBlock N))) S +
             starRingEnd ℂ (annih j (annih i (slaterState (leftBlock N))) S) *
               annih l (annih k (slaterState (rightBlock N))) S +
             starRingEnd ℂ (annih j (annih i (slaterState (rightBlock N))) S) *
               annih l (annih k (slaterState (leftBlock N))) S) := by
        ring
      rw [hrew, hsq2, hc1, hc2, add_zero, add_zero]
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hH_slater : ∀ (B : Finset (Fin (2 * N))) (p q : Fin (2 * N) × Fin (2 * N)),
      Hmat (slaterState B) p q =
        (if p.1 = q.1 ∧ p.2 = q.2 ∧ p.1 ≠ p.2 ∧ p.1 ∈ B ∧ p.2 ∈ B then (1 : ℂ) else 0) -
        (if p.1 = q.2 ∧ p.2 = q.1 ∧ p.1 ≠ p.2 ∧ p.1 ∈ B ∧ p.2 ∈ B then 1 else 0) := by
    intro B p q
    have hL0 := (c01_fock_car_slater_and_majtey_obstruction.2.2.1 (2 * N) B).2.2.2.2.2.2.2
    unfold Lcum at hL0
    have hC0 : Cmat (slaterState B) p q = 0 := by
      have hnn : ∀ p' : Fin (2 * N) × Fin (2 * N),
          0 ≤ ∑ q' : Fin (2 * N) × Fin (2 * N), ‖Cmat (slaterState B) p' q'‖ ^ 2 :=
        fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ => hnn p').mp hL0 p (Finset.mem_univ p)
      have hq0 := (Finset.sum_eq_zero_iff_of_nonneg fun q' _ => sq_nonneg _).mp hp0 q (Finset.mem_univ q)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hq0)
    have hHeq : Hmat (slaterState B) p q = H0mat (slaterState B) p q := sub_eq_zero.mp hC0
    rw [hHeq]
    unfold H0mat
    have hg1 : ∀ a b : Fin (2 * N), gamma1 (slaterState B) a b = if a = b ∧ a ∈ B then 1 else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab
        have h1 : gamma1 (slaterState B) a a = (occ (slaterState B) a : ℂ) :=
          fockInner_self_eq_normSq _
        have h2 := (c01_fock_car_slater_and_majtey_obstruction.2.2.1 (2 * N) B).2.2.1 a
        rw [h1, h2]; by_cases ha : a ∈ B <;> simp [ha]
      · simp only [hab, false_and, ↓reduceIte]
        unfold gamma1 fockInner
        refine Finset.sum_eq_zero fun S _ => ?_
        unfold annih slaterState
        by_cases haS : a ∈ S
        · simp [haS]
        · by_cases hbS : b ∈ S
          · simp [hbS]
          · by_cases h1 : insert a S = B
            · have h2 : insert b S ≠ B := by
                intro h2
                have haB : a ∈ insert b S := h2.symm ▸ (h1 ▸ Finset.mem_insert_self a S)
                rcases Finset.mem_insert.mp haB with rfl | haS'
                · exact hab rfl
                · exact haS haS'
              simp [haS, hbS, h1, h2]
            · simp [haS, h1]
    rcases p with ⟨i, j⟩
    rcases q with ⟨k, l⟩
    simp only [hg1]
    by_cases hij : i = j
    · subst hij
      simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, sub_self]
      ring
    · by_cases h1 : i = k ∧ j = l
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [hij, Ne.symm hij, ne_eq, not_false_eq_true, true_and, false_and,
          ↓reduceIte, mul_zero, sub_zero]
        by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B <;> simp [hiB, hjB]
      · by_cases h2 : i = l ∧ j = k
        · rcases h2 with ⟨rfl, rfl⟩
          simp only [hij, Ne.symm hij, ne_eq, not_false_eq_true, true_and, false_and,
            ↓reduceIte, mul_zero, zero_sub]
          by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B <;> simp [hiB, hjB]
        · have hA : ¬(i = k ∧ j = l ∧ i ≠ j ∧ i ∈ B ∧ j ∈ B) := fun h => h1 ⟨h.1, h.2.1⟩
          have hB : ¬(i = l ∧ j = k ∧ i ≠ j ∧ i ∈ B ∧ j ∈ B) := fun h => h2 ⟨h.1, h.2.1⟩
          simp only [hA, hB, ↓reduceIte, sub_self]
          have hP1 : (if i = k ∧ i ∈ B then (1 : ℂ) else 0) * (if j = l ∧ j ∈ B then 1 else 0) = 0 := by
            by_cases hik : i = k
            · have hjl : j ≠ l := fun h => h1 ⟨hik, h⟩
              simp [hjl]
            · simp [hik]
          have hP2 : (if i = l ∧ i ∈ B then (1 : ℂ) else 0) * (if j = k ∧ j ∈ B then 1 else 0) = 0 := by
            by_cases hil : i = l
            · have hjk : j ≠ k := fun h => h2 ⟨hil, h⟩
              simp [hjk]
            · simp [hil]
          rw [hP1, hP2, sub_self]
  have hCnorm : ∀ p q : Fin (2 * N) × Fin (2 * N),
      ‖Cmat (disjointSlaterSuperpos N) p q‖ ^ 2 =
        if p.1 ≠ p.2 ∧ (p = q ∨ p = (q.2, q.1)) then (1 / 16 : ℝ) else 0 := by
    intro ⟨i, j⟩ ⟨k, l⟩
    unfold Cmat H0mat
    rw [hHmat_split (i, j) (k, l), hH_slater (leftBlock N), hH_slater (rightBlock N)]
    simp only [hgamma1]
    by_cases hij : i = j
    · subst hij
      simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, sub_self, add_zero,
        mul_zero, zero_sub]
      have h0 : (if i = k then (1 / 2 : ℂ) else 0) * (if i = l then 1 / 2 else 0) -
          (if i = l then 1 / 2 else 0) * (if i = k then 1 / 2 else 0) = 0 := by ring
      rw [h0, neg_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    · by_cases h1 : (i, j) = (k, l)
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        simp only [hij, ne_eq, not_false_eq_true, true_and, true_or, ↓reduceIte,
          Ne.symm hij, false_and, sub_zero, mul_zero]
        by_cases hi : i.val < N <;> by_cases hj : j.val < N
        · have hiL : i ∈ leftBlock N := (hmem_LR i).1.mpr hi
          have hjL : j ∈ leftBlock N := (hmem_LR j).1.mpr hj
          have hiR : i ∉ rightBlock N := by rw [(hmem_LR i).2]; omega
          simp [hiL, hjL, hiR]; norm_num
        · have hiL : i ∈ leftBlock N := (hmem_LR i).1.mpr hi
          have hjL : j ∉ leftBlock N := by rw [(hmem_LR j).1]; omega
          have hiR : i ∉ rightBlock N := by rw [(hmem_LR i).2]; omega
          simp [hiL, hjL, hiR]; norm_num
        · have hiL : i ∉ leftBlock N := by rw [(hmem_LR i).1]; omega
          have hjR : j ∉ rightBlock N := by rw [(hmem_LR j).2]; omega
          simp [hiL, hjR]; norm_num
        · have hiL : i ∉ leftBlock N := by rw [(hmem_LR i).1]; omega
          have hiR : i ∈ rightBlock N := (hmem_LR i).2.mpr (by omega)
          have hjR : j ∈ rightBlock N := (hmem_LR j).2.mpr (by omega)
          simp [hiL, hiR, hjR]; norm_num
      · by_cases h2 : (i, j) = (l, k)
        · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          simp only [hij, ne_eq, not_false_eq_true, true_and, or_true, ↓reduceIte,
            Ne.symm hij, false_and, zero_sub, zero_mul]
          by_cases hi : i.val < N <;> by_cases hj : j.val < N
          · have hiL : i ∈ leftBlock N := (hmem_LR i).1.mpr hi
            have hjL : j ∈ leftBlock N := (hmem_LR j).1.mpr hj
            have hiR : i ∉ rightBlock N := by rw [(hmem_LR i).2]; omega
            simp [hiL, hjL, hiR]; norm_num
          · have hiL : i ∈ leftBlock N := (hmem_LR i).1.mpr hi
            have hjL : j ∉ leftBlock N := by rw [(hmem_LR j).1]; omega
            have hiR : i ∉ rightBlock N := by rw [(hmem_LR i).2]; omega
            simp [hiL, hjL, hiR]; norm_num
          · have hiL : i ∉ leftBlock N := by rw [(hmem_LR i).1]; omega
            have hjR : j ∉ rightBlock N := by rw [(hmem_LR j).2]; omega
            simp [hiL, hjR]; norm_num
          · have hiL : i ∉ leftBlock N := by rw [(hmem_LR i).1]; omega
            have hiR : i ∈ rightBlock N := (hmem_LR i).2.mpr (by omega)
            have hjR : j ∈ rightBlock N := (hmem_LR j).2.mpr (by omega)
            simp [hiL, hiR, hjR]; norm_num
        · have h1' : ¬(i = k ∧ j = l) := fun h => h1 (Prod.ext h.1 h.2)
          have h2' : ¬(i = l ∧ j = k) := fun h => h2 (Prod.ext h.1 h.2)
          have hA1 : ¬(i = k ∧ j = l ∧ i ≠ j ∧ i ∈ leftBlock N ∧ j ∈ leftBlock N) := fun h => h1' ⟨h.1, h.2.1⟩
          have hA2 : ¬(i = l ∧ j = k ∧ i ≠ j ∧ i ∈ leftBlock N ∧ j ∈ leftBlock N) := fun h => h2' ⟨h.1, h.2.1⟩
          have hB1 : ¬(i = k ∧ j = l ∧ i ≠ j ∧ i ∈ rightBlock N ∧ j ∈ rightBlock N) := fun h => h1' ⟨h.1, h.2.1⟩
          have hB2 : ¬(i = l ∧ j = k ∧ i ≠ j ∧ i ∈ rightBlock N ∧ j ∈ rightBlock N) := fun h => h2' ⟨h.1, h.2.1⟩
          have hP1 : (if i = k then (1 / 2 : ℂ) else 0) * (if j = l then 1 / 2 else 0) = 0 := by
            by_cases hik : i = k
            · have hjl : j ≠ l := fun h => h1' ⟨hik, h⟩
              simp [hjl]
            · simp [hik]
          have hP2 : (if i = l then (1 / 2 : ℂ) else 0) * (if j = k then 1 / 2 else 0) = 0 := by
            by_cases hil : i = l
            · have hjk : j ≠ k := fun h => h2' ⟨hil, h⟩
              simp [hjk]
            · simp [hil]
          simp only [h1, h2, or_self, and_false, hA1, hA2, hB1, hB2, ↓reduceIte, hP1, hP2,
            sub_self, add_zero, mul_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  have hLcum : Lcum (disjointSlaterSuperpos N) = (1 / 4 : ℝ) * (Nat.choose (2 * N) 2 : ℝ) := by
    unfold Lcum
    simp_rw [hCnorm]
    have hinner : ∀ p : Fin (2 * N) × Fin (2 * N),
        (∑ q : Fin (2 * N) × Fin (2 * N),
          if p.1 ≠ p.2 ∧ (p = q ∨ p = (q.2, q.1)) then (1 / 16 : ℝ) else 0) =
        if p.1 ≠ p.2 then (1 / 8 : ℝ) else 0 := by
      intro ⟨i, j⟩
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
        have hsub : (∑ q : Fin (2 * N) × Fin (2 * N),
            if (i, j) = q ∨ (i, j) = (q.2, q.1) then (1 / 16 : ℝ) else 0) =
            ∑ q ∈ ({(i, j), (j, i)} : Finset (Fin (2 * N) × Fin (2 * N))),
              if (i, j) = q ∨ (i, j) = (q.2, q.1) then (1 / 16 : ℝ) else 0 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun ⟨k, l⟩ _ hnot => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
          have h1 : (i, j) ≠ (k, l) := fun h => hnot.1 ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
          have h2 : (i, j) ≠ (l, k) := fun h => hnot.2 ⟨(Prod.mk.inj h).2.symm, (Prod.mk.inj h).1.symm⟩
          simp [h1, h2]
        rw [hsub, Finset.sum_pair (by intro h; exact hij (Prod.mk.inj h).1)]
        norm_num
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin (2 * N),
        (∑ j : Fin (2 * N), if i ≠ j then (1 / 8 : ℝ) else 0) =
        ((2 * N : ℝ) - 1) * (1 / 8 : ℝ) := by
      intro i
      rw [← Finset.sum_filter]
      have hflt : Finset.univ.filter (fun j : Fin (2 * N) => i ≠ j) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [hflt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ 2 * N),
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hch : (Nat.choose (2 * N) 2 : ℝ) = (2 * (N : ℝ)) * (2 * (N : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have h2 : 2 ∣ (2 * N) * (2 * N - 1) := (Nat.even_mul_pred_self (2 * N)).two_dvd
      have hcast : (((2 * N) * (2 * N - 1) / 2 : ℕ) : ℝ) * 2 = (((2 * N) * (2 * N - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel h2
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * N), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one] at hcast
      linarith
    rw [hch]; push_cast; ring
  have hratio : Lcum (disjointSlaterSuperpos N) / Delta1 N (disjointSlaterSuperpos N) = (N : ℝ) - 1 / 2 := by
    rw [hLcum, hDelta1]
    have hch : (Nat.choose (2 * N) 2 : ℝ) = (2 * (N : ℝ)) * (2 * (N : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have h2 : 2 ∣ (2 * N) * (2 * N - 1) := (Nat.even_mul_pred_self (2 * N)).two_dvd
      have hcast : (((2 * N) * (2 * N - 1) / 2 : ℕ) : ℝ) * 2 = (((2 * N) * (2 * N - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel h2
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * N), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one] at hcast
      linarith
    rw [hch]
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
    ring
  exact ⟨hunit, hnpart, hgamma1, hDelta1, hLcum, hratio⟩

theorem c02_hodge_particle_hole_and_disjoint_slater :
    (∀ (d N : ℕ) (ψ : Fock d), IsNParticle d N ψ → IsNParticle d (d - N) (hodgeStar ψ)) ∧
    (∀ (d : ℕ) (ψ φ : Fock d),
      fockInner (hodgeStar ψ) (hodgeStar φ) = starRingEnd ℂ (fockInner ψ φ)) ∧
    (∀ (d : ℕ) (i : Fin d) (ψ : Fock d),
      annih i (hodgeStar ψ) = hodgeStar (creat i ψ)) ∧
    (∀ (d : ℕ) (i j k l : Fin d) (ψ : Fock d) (S : Finset (Fin d)),
      annih j (annih i (creat k (creat l ψ))) S =
        ((if i = k ∧ j = l then (1 : ℂ) else 0) - (if i = l ∧ j = k then 1 else 0)) * ψ S
        - (if i = k then creat l (annih j ψ) S else 0)
        - (if j = l then creat k (annih i ψ) S else 0)
        + (if i = l then creat k (annih j ψ) S else 0)
        + (if j = k then creat l (annih i ψ) S else 0)
        + creat k (creat l (annih j (annih i ψ))) S) ∧
    (∀ (d N : ℕ) (ψ : Fock d),
      N ≤ d → IsUnitState ψ → IsNParticle d N ψ → IsNaturalBasis ψ →
      (∀ i : Fin d, occ (hodgeStar ψ) i = 1 - occ ψ i) ∧
      Delta1 (d - N) (hodgeStar ψ) = Delta1 N ψ ∧
      (∀ i j : Fin d, i ≠ j → pij (hodgeStar ψ) i j = 1 - occ ψ i - occ ψ j + pij ψ i j) ∧
      D2 (d - N) (hodgeStar ψ) = D2 N ψ + ((d : ℝ) - 2 * (N : ℝ)) * Delta1 N ψ) ∧
    (∀ N : ℕ, 3 ≤ N →
      IsUnitState (disjointSlaterSuperpos N) ∧
      IsNParticle (2 * N) N (disjointSlaterSuperpos N) ∧
      (∀ i j : Fin (2 * N),
        gamma1 (disjointSlaterSuperpos N) i j = if i = j then (1 / 2 : ℂ) else 0) ∧
      Delta1 N (disjointSlaterSuperpos N) = (N : ℝ) / 2 ∧
      Lcum (disjointSlaterSuperpos N) = (1 / 4 : ℝ) * (Nat.choose (2 * N) 2 : ℝ) ∧
      Lcum (disjointSlaterSuperpos N) / Delta1 N (disjointSlaterSuperpos N) = (N : ℝ) - 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d N ψ hψ; exact hodgeStar_isNParticle ψ hψ
  · intro d ψ φ; exact hodgeStar_inner ψ φ
  · intro d i ψ; exact annih_hodgeStar i ψ
  · intro d i j k l ψ S; exact car_normal_order_4 i j k l ψ S
  · intro d N ψ hNd hunit hnpart hnat; exact hodge_particle_hole ψ hNd hunit hnpart hnat
  · intro N hN; exact disjoint_slater_witness hN

end FermionicCLR
