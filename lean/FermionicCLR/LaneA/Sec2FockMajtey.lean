-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FermionicCLR.Core.FockSpace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Fermionic Fock Space, CAR, Slater Invariants, and Proposition 2.1 (`c01`)

Proves `FermionicCLR.c01_fock_car_slater_and_majtey_obstruction` unconditionally from Mathlib:
exact CAR and adjunction on `Fock d`, Slater determinant invariants (`P₁ = N`, `Δ = 0`,
`P₂ = C(N,2)`, `D₂ = 0`, `L = 0`), the complete proof of Proposition 2.1 (`N = 4, d = 8`
uniform AGP obstruction to single-particle diagonalization), and the universal `1/6`
coordinate-pair bound for unit 4-fermion states.
-/

@[expose] public section

open scoped BigOperators

namespace FermionicCLR

private theorem re_finset_sum {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re :=
  map_sum Complex.reAddGroupHom f s

/-! ### Basic Jordan–Wigner sign and CAR identities -/

private theorem jwSign_mul_self {d : ℕ} (S : Finset (Fin d)) (i : Fin d) :
    jwSign S i * jwSign S i = 1 := by
  unfold jwSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private theorem jwSign_conj {d : ℕ} (S : Finset (Fin d)) (i : Fin d) :
    starRingEnd ℂ (jwSign S i) = jwSign S i := by
  unfold jwSign
  simp

private theorem jwSign_norm {d : ℕ} (S : Finset (Fin d)) (i : Fin d) :
    ‖jwSign S i‖ = 1 := by
  unfold jwSign
  rw [norm_pow, norm_neg, norm_one, one_pow]

private theorem jwSign_insert_of_lt {d : ℕ} {S : Finset (Fin d)} {i j : Fin d}
    (hij : i < j) (hi : i ∉ S) :
    jwSign (insert i S) j = -jwSign S j := by
  unfold jwSign
  have hflt : (insert i S).filter (· < j) = insert i (S.filter (· < j)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hxj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hxj⟩
    · rintro (rfl | ⟨hx, hxj⟩)
      · exact ⟨Or.inl rfl, hij⟩
      · exact ⟨Or.inr hx, hxj⟩
  have hnotmem : i ∉ S.filter (· < j) := by
    simp [hi]
  rw [hflt, Finset.card_insert_of_notMem hnotmem, pow_succ]
  ring

private theorem jwSign_insert_of_ge {d : ℕ} {S : Finset (Fin d)} {i j : Fin d}
    (hji : j ≤ i) :
    jwSign (insert i S) j = jwSign S j := by
  unfold jwSign
  have hflt : (insert i S).filter (· < j) = S.filter (· < j) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hxj⟩
      · exact absurd hxj (not_lt.mpr hji)
      · exact ⟨hx, hxj⟩
    · rintro ⟨hx, hxj⟩
      exact ⟨Or.inr hx, hxj⟩
  rw [hflt]

private theorem jwSign_erase_of_lt {d : ℕ} {S : Finset (Fin d)} {i j : Fin d}
    (hij : i < j) (hi : i ∈ S) :
    jwSign (S.erase i) j = -jwSign S j := by
  have h := jwSign_insert_of_lt (S := S.erase i) hij (Finset.notMem_erase i S)
  rw [Finset.insert_erase hi] at h
  linear_combination h

private theorem jwSign_erase_of_ge {d : ℕ} {S : Finset (Fin d)} {i j : Fin d}
    (hji : j ≤ i) (hi : i ∈ S) :
    jwSign (S.erase i) j = jwSign S j := by
  have h := jwSign_insert_of_ge (S := S.erase i) hji
  rw [Finset.insert_erase hi] at h
  exact h.symm

private theorem car_annih_annih {d : ℕ} (i j : Fin d) (ψ : Fock d) (S : Finset (Fin d)) :
    annih i (annih j ψ) S + annih j (annih i ψ) S = 0 := by
  unfold annih
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [hi, hj, Finset.mem_insert, hij.ne, hij.ne']
    have h1 := jwSign_insert_of_lt hij hi
    have h2 := jwSign_insert_of_ge (S := S) (le_of_lt hij)
    rw [Finset.insert_comm, h1, h2]
    ring
  · by_cases hi : i ∈ S <;> simp [hi]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [hi, hj, Finset.mem_insert, hji.ne, hji.ne']
    have h1 := jwSign_insert_of_lt hji hj
    have h2 := jwSign_insert_of_ge (S := S) (le_of_lt hji)
    rw [Finset.insert_comm, h1, h2]
    ring

private theorem car_creat_creat {d : ℕ} (i j : Fin d) (ψ : Fock d) (S : Finset (Fin d)) :
    creat i (creat j ψ) S + creat j (creat i ψ) S = 0 := by
  unfold creat
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [hi, hj, Finset.mem_erase, hij.ne, hij.ne']
    have h1 : jwSign ((S.erase i).erase j) j = jwSign (S.erase i) j :=
      jwSign_erase_of_ge (le_refl j) (Finset.mem_erase.mpr ⟨hij.ne', hj⟩)
    have h2 : jwSign (S.erase i) j = -jwSign S j := jwSign_erase_of_lt hij hi
    have h3 : jwSign ((S.erase j).erase i) i = jwSign (S.erase j) i :=
      jwSign_erase_of_ge (le_refl i) (Finset.mem_erase.mpr ⟨hij.ne, hi⟩)
    have h4 : jwSign (S.erase j) i = jwSign S i := jwSign_erase_of_ge (le_of_lt hij) hj
    have h5 : jwSign (S.erase i) i = jwSign S i := jwSign_erase_of_ge (le_refl i) hi
    have h6 : jwSign (S.erase j) j = jwSign S j := jwSign_erase_of_ge (le_refl j) hj
    rw [h1, h2, h3, h4, h5, h6, Finset.erase_right_comm]
    ring
  · by_cases hi : i ∈ S <;> simp [hi]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [hi, hj, Finset.mem_erase, hji.ne, hji.ne']
    have h1 : jwSign ((S.erase i).erase j) j = jwSign (S.erase i) j :=
      jwSign_erase_of_ge (le_refl j) (Finset.mem_erase.mpr ⟨hji.ne, hj⟩)
    have h2 : jwSign (S.erase i) j = jwSign S j := jwSign_erase_of_ge (le_of_lt hji) hi
    have h3 : jwSign ((S.erase j).erase i) i = jwSign (S.erase j) i :=
      jwSign_erase_of_ge (le_refl i) (Finset.mem_erase.mpr ⟨hji.ne', hi⟩)
    have h4 : jwSign (S.erase j) i = -jwSign S i := jwSign_erase_of_lt hji hj
    have h5 : jwSign (S.erase i) i = jwSign S i := jwSign_erase_of_ge (le_refl i) hi
    have h6 : jwSign (S.erase j) j = jwSign S j := jwSign_erase_of_ge (le_refl j) hj
    rw [h1, h2, h3, h4, h5, h6, Finset.erase_right_comm]
    ring

private theorem car_annih_creat {d : ℕ} (i j : Fin d) (ψ : Fock d) (S : Finset (Fin d)) :
    annih i (creat j ψ) S + creat j (annih i ψ) S = if i = j then ψ S else 0 := by
  unfold annih creat
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [hi, hj, Finset.mem_insert, Finset.mem_erase, hij.ne, hij.ne']
    have h1' : (insert i S).erase j = insert i (S.erase j) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxj, rfl | hx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxj, hx⟩
      · rintro (rfl | ⟨hxj, hx⟩)
        · exact ⟨hij.ne, Or.inl rfl⟩
        · exact ⟨hxj, Or.inr hx⟩
    rw [h1']
    have hs1 : jwSign (insert i (S.erase j)) j = -jwSign (S.erase j) j :=
      jwSign_insert_of_lt hij (by simp [hi])
    have hs2 : jwSign (S.erase j) i = jwSign S i :=
      jwSign_erase_of_ge (le_of_lt hij) hj
    rw [hs1, hs2]
    ring
  · by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        Finset.insert_erase, zero_add]
      rw [← mul_assoc, jwSign_mul_self, one_mul]
    · simp only [hi, ↓reduceIte, Finset.mem_insert, true_or, add_zero]
      rw [Finset.erase_insert hi, ← mul_assoc, jwSign_mul_self, one_mul]
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [hi, hj, Finset.mem_insert, Finset.mem_erase, hji.ne, hji.ne']
    have h1' : (insert i S).erase j = insert i (S.erase j) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxj, rfl | hx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxj, hx⟩
      · rintro (rfl | ⟨hxj, hx⟩)
        · exact ⟨hji.ne', Or.inl rfl⟩
        · exact ⟨hxj, Or.inr hx⟩
    rw [h1']
    have hs1 : jwSign (insert i (S.erase j)) j = jwSign (S.erase j) j :=
      jwSign_insert_of_ge (le_of_lt hji)
    have hs2 : jwSign (S.erase j) i = -jwSign S i :=
      jwSign_erase_of_lt hji hj
    rw [hs1, hs2]
    ring

private theorem annih_adjoint_creat {d : ℕ} (i : Fin d) (ψ φ : Fock d) :
    fockInner (annih i ψ) φ = fockInner ψ (creat i φ) := by
  unfold fockInner annih creat
  have hL : (∑ S : Finset (Fin d),
      starRingEnd ℂ (if i ∈ S then 0 else jwSign S i * ψ (insert i S)) * φ S) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => i ∉ S),
        starRingEnd ℂ (jwSign S i * ψ (insert i S)) * φ S := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  have hR : (∑ T : Finset (Fin d),
      starRingEnd ℂ (ψ T) * (if i ∈ T then jwSign (T.erase i) i * φ (T.erase i) else 0)) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin d) => i ∈ T),
        starRingEnd ℂ (ψ T) * (jwSign (T.erase i) i * φ (T.erase i)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hi : i ∈ T <;> simp [hi]
  rw [hL, hR]
  refine Finset.sum_nbij' (fun S => insert i S) (fun T => T.erase i) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact Finset.mem_insert_self i S
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact Finset.notMem_erase i T
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.erase_insert hS
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.insert_erase hT
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [Finset.erase_insert hS, map_mul, jwSign_conj]
    ring

/-! ### Norm contraction and Slater determinant invariants -/

private theorem fockNormSq_annih_le {d : ℕ} (i : Fin d) (ψ : Fock d) :
    fockNormSq (annih i ψ) ≤ fockNormSq ψ := by
  unfold fockNormSq annih
  have hL : (∑ S : Finset (Fin d), ‖if i ∈ S then (0 : ℂ) else jwSign S i * ψ (insert i S)‖ ^ 2) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin d) => i ∈ T), ‖ψ T‖ ^ 2 := by
    have h1 : (∑ S : Finset (Fin d),
        ‖if i ∈ S then (0 : ℂ) else jwSign S i * ψ (insert i S)‖ ^ 2) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => i ∉ S), ‖ψ (insert i S)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, jwSign_norm]
    rw [h1]
    refine Finset.sum_nbij' (fun S => insert i S) (fun T => T.erase i) ?_ ?_ ?_ ?_ ?_
    · intro S _; simp
    · intro T _; simp
    · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.erase_insert hS
    · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact Finset.insert_erase hT
    · intro S _; rfl
  rw [hL]
  exact Finset.sum_le_univ_sum_of_nonneg fun T => sq_nonneg _

private theorem annih_slaterState {d : ℕ} (i : Fin d) (S T : Finset (Fin d)) :
    annih i (slaterState S) T =
      if i ∈ S ∧ T = S.erase i then jwSign (S.erase i) i else 0 := by
  unfold annih slaterState
  by_cases hi : i ∈ T
  · have hne : ¬(i ∈ S ∧ T = S.erase i) := by
      rintro ⟨_, rfl⟩; exact Finset.notMem_erase i S hi
    simp [hi, hne]
  · by_cases hEq : insert i T = S
    · have hiS : i ∈ S := hEq ▸ Finset.mem_insert_self i T
      have hT : T = S.erase i := by rw [← hEq, Finset.erase_insert hi]
      simp [hiS, hT]
    · have hne : ¬(i ∈ S ∧ T = S.erase i) := by
        rintro ⟨hiS, rfl⟩
        exact hEq (Finset.insert_erase hiS)
      simp [hi, hEq, hne]

private theorem slater_invariants {d : ℕ} (S : Finset (Fin d)) :
    IsUnitState (slaterState S) ∧
    IsNParticle d S.card (slaterState S) ∧
    (∀ i : Fin d, occ (slaterState S) i = if i ∈ S then 1 else 0) ∧
    P1 (slaterState S) = (S.card : ℝ) ∧
    Delta1 S.card (slaterState S) = 0 ∧
    P2 (slaterState S) = (Nat.choose S.card 2 : ℝ) ∧
    D2 S.card (slaterState S) = 0 ∧
    Lcum (slaterState S) = 0 := by
  have hunit : IsUnitState (slaterState S) := by
    unfold IsUnitState fockNormSq slaterState
    rw [Finset.sum_eq_single S]
    · simp [norm_one]
    · intro T _ hTS; simp [hTS]
    · intro h; exact absurd (Finset.mem_univ S) h
  have hnpart : IsNParticle d S.card (slaterState S) := by
    intro T hcard
    unfold slaterState
    have hne : T ≠ S := fun h => hcard (h ▸ rfl)
    simp [hne]
  have hgamma1 : ∀ i j : Fin d,
      gamma1 (slaterState S) i j = if i = j ∧ i ∈ S then 1 else 0 := by
    intro i j
    unfold gamma1 fockInner
    simp_rw [annih_slaterState]
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single (S.erase i)]
      · by_cases hij : i = j
        · subst hij
          simp only [hi, and_self, ↓reduceIte, jwSign_conj]
          exact jwSign_mul_self (S.erase i) i
        · have hne : S.erase i ≠ S.erase j := by
            intro h
            have hi_in : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
            rw [← h] at hi_in
            exact Finset.notMem_erase i S hi_in
          simp [hij, hne]
      · intro T _ hT; simp [hT]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hi]
  have hocc : ∀ i : Fin d, occ (slaterState S) i = if i ∈ S then 1 else 0 := by
    intro i
    unfold occ fockNormSq
    simp_rw [annih_slaterState]
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single (S.erase i)]
      · simp [hi, jwSign_norm]
      · intro T _ hT; simp [hT]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hi]
  have hP1 : P1 (slaterState S) = (S.card : ℝ) := by
    unfold P1
    simp_rw [hgamma1]
    have h1 : ∀ i : Fin d, (∑ j : Fin d, ‖if i = j ∧ i ∈ S then (1 : ℂ) else 0‖ ^ 2) =
        if i ∈ S then (1 : ℝ) else 0 := by
      intro i
      rw [Finset.sum_eq_single i]
      · by_cases hi : i ∈ S <;> simp [hi, norm_one]
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [h1]
    simp
  have hDelta1 : Delta1 S.card (slaterState S) = 0 := by
    unfold Delta1; rw [hP1]; ring
  have hHmat_eq_H0 : ∀ p q : Fin d × Fin d,
      Hmat (slaterState S) p q = H0mat (slaterState S) p q := by
    intro ⟨k, l⟩ ⟨m, n⟩
    unfold H0mat
    simp_rw [hgamma1]
    have hann2 : ∀ a b : Fin d, ∀ T : Finset (Fin d),
        annih b (annih a (slaterState S)) T =
          if a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ T = (S.erase a).erase b then
            jwSign ((S.erase a).erase b) b * jwSign (S.erase a) a
          else 0 := by
      intro a b T
      change (if b ∈ T then 0 else jwSign T b * annih a (slaterState S) (insert b T)) = _
      rw [annih_slaterState]
      by_cases hbT : b ∈ T
      · have hne : ¬(a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ T = (S.erase a).erase b) := by
          rintro ⟨_, _, _, rfl⟩; exact Finset.notMem_erase b _ hbT
        simp [hbT, hne]
      · by_cases hcond : a ∈ S ∧ insert b T = S.erase a
        · rcases hcond with ⟨haS, hins⟩
          have hbSa : b ∈ S.erase a := hins ▸ Finset.mem_insert_self b T
          have hba : b ≠ a := (Finset.mem_erase.mp hbSa).1
          have hbS : b ∈ S := (Finset.mem_erase.mp hbSa).2
          have hT : T = (S.erase a).erase b := by rw [← hins, Finset.erase_insert hbT]
          subst hT
          simp only [hbT, haS, hbS, hba.symm, ne_eq, not_false_eq_true, and_self, hins, ↓reduceIte]
        · have hne : ¬(a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ T = (S.erase a).erase b) := by
            rintro ⟨haS, hbS, hab, rfl⟩
            have hbSa : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
            exact hcond ⟨haS, Finset.insert_erase hbSa⟩
          simp [hbT, hcond, hne]
    unfold Hmat fockInner
    dsimp only
    by_cases hkl : k ∈ S ∧ l ∈ S ∧ k ≠ l
    · rcases hkl with ⟨hkS, hlS, hklne⟩
      have hkl_supp : ∀ T, annih l (annih k (slaterState S)) T =
          if T = (S.erase k).erase l then
            jwSign ((S.erase k).erase l) l * jwSign (S.erase k) k
          else 0 := by
        intro T; rw [hann2]; simp [hkS, hlS, hklne]
      simp_rw [hkl_supp]
      rw [Finset.sum_eq_single ((S.erase k).erase l)]
      · simp only [↓reduceIte]
        by_cases h1 : k = m ∧ l = n
        · rcases h1 with ⟨rfl, rfl⟩
          rw [hann2]
          simp only [hkS, hlS, hklne, Ne.symm hklne, ne_eq, not_false_eq_true, and_self,
            false_and, ↓reduceIte, map_mul, jwSign_conj, mul_one, mul_zero, sub_zero]
          have hsq1 := jwSign_mul_self ((S.erase k).erase l) l
          have hsq2 := jwSign_mul_self (S.erase k) k
          linear_combination jwSign ((S.erase k).erase l) l * jwSign ((S.erase k).erase l) l * hsq2 + hsq1
        · by_cases h2 : k = n ∧ l = m
          · rcases h2 with ⟨rfl, rfl⟩
            have hanti : annih k (annih l (slaterState S)) ((S.erase k).erase l) =
                -annih l (annih k (slaterState S)) ((S.erase k).erase l) := by
              have h := car_annih_annih k l (slaterState S) ((S.erase k).erase l)
              linear_combination h
            rw [hanti, hkl_supp]
            simp only [↓reduceIte, mul_neg, map_mul, jwSign_conj, hkS, hlS, hklne, Ne.symm hklne,
              false_and, and_self, mul_one, mul_zero, zero_sub]
            have hsq1 := jwSign_mul_self ((S.erase k).erase l) l
            have hsq2 := jwSign_mul_self (S.erase k) k
            linear_combination -(jwSign ((S.erase k).erase l) l * jwSign ((S.erase k).erase l) l * hsq2 + hsq1)
          · rw [hann2]
            have hneq_set : ¬(m ∈ S ∧ n ∈ S ∧ m ≠ n ∧
                (S.erase k).erase l = (S.erase m).erase n) := by
              rintro ⟨hmS, hnS, hmn, hset⟩
              have hmem_k : k ∉ (S.erase m).erase n := by
                rw [← hset]; simp
              have hk_eq : k = m ∨ k = n := by
                simp only [Finset.mem_erase, not_and_or, not_not] at hmem_k
                rcases hmem_k with rfl | rfl | hknot
                · exact Or.inr rfl
                · exact Or.inl rfl
                · exact absurd hkS hknot
              have hmem_l : l ∉ (S.erase m).erase n := by
                rw [← hset]; simp
              have hl_eq : l = m ∨ l = n := by
                simp only [Finset.mem_erase, not_and_or, not_not] at hmem_l
                rcases hmem_l with rfl | rfl | hlnot
                · exact Or.inr rfl
                · exact Or.inl rfl
                · exact absurd hlS hlnot
              rcases hk_eq with rfl | rfl <;> rcases hl_eq with rfl | rfl
              · exact hklne rfl
              · exact h1 ⟨rfl, rfl⟩
              · exact h2 ⟨rfl, rfl⟩
              · exact hklne rfl
            simp only [hneq_set, ↓reduceIte, mul_zero]
            by_cases hkm : k = m <;> by_cases hln : l = n <;>
              by_cases hkn : k = n <;> by_cases hlm : l = m <;>
              simp_all
      · intro T _ hT; simp [hT]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : ∀ T, annih l (annih k (slaterState S)) T = 0 := by
        intro T; rw [hann2]
        have hcond : ¬(k ∈ S ∧ l ∈ S ∧ k ≠ l ∧ T = (S.erase k).erase l) := fun h => hkl ⟨h.1, h.2.1, h.2.2.1⟩
        simp only [hcond, ↓reduceIte]
      simp_rw [hzero]
      simp only [map_zero, zero_mul, Finset.sum_const_zero]
      by_cases hkS : k ∈ S
      · by_cases hlS : l ∈ S
        · have hkl_eq : k = l := by
            by_contra hne; exact hkl ⟨hkS, hlS, hne⟩
          subst hkl_eq; ring
        · simp [hlS]
      · simp [hkS]
  have hLcum : Lcum (slaterState S) = 0 := by
    unfold Lcum Cmat
    simp_rw [hHmat_eq_H0, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      Finset.sum_const_zero]
  have hP2 : P2 (slaterState S) = (Nat.choose S.card 2 : ℝ) := by
    unfold P2
    simp_rw [hHmat_eq_H0]
    unfold H0mat
    simp_rw [hgamma1]
    have hsum : (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
        ‖(if p.1 = q.1 ∧ p.1 ∈ S then (1 : ℂ) else 0) *
          (if p.2 = q.2 ∧ p.2 ∈ S then 1 else 0) -
         (if p.1 = q.2 ∧ p.1 ∈ S then 1 else 0) *
          (if p.2 = q.1 ∧ p.2 ∈ S then 1 else 0)‖ ^ 2) =
        2 * (S.card : ℝ) * ((S.card : ℝ) - 1) := by
      have hinner : ∀ p : Fin d × Fin d,
          (∑ q : Fin d × Fin d,
            ‖(if p.1 = q.1 ∧ p.1 ∈ S then (1 : ℂ) else 0) *
              (if p.2 = q.2 ∧ p.2 ∈ S then 1 else 0) -
             (if p.1 = q.2 ∧ p.1 ∈ S then 1 else 0) *
              (if p.2 = q.1 ∧ p.2 ∈ S then 1 else 0)‖ ^ 2) =
          if p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 then 2 else 0 := by
        intro ⟨k, l⟩
        by_cases hkS : k ∈ S
        · by_cases hlS : l ∈ S
          · by_cases hkl : k = l
            · subst hkl
              have h0 : ∀ q : Fin d × Fin d,
                  (if k = q.1 ∧ k ∈ S then (1 : ℂ) else 0) *
                    (if k = q.2 ∧ k ∈ S then 1 else 0) -
                  (if k = q.2 ∧ k ∈ S then 1 else 0) *
                    (if k = q.1 ∧ k ∈ S then 1 else 0) = 0 := fun q => by ring
              simp_rw [h0]
              simp
            · have hsplit : (∑ q : Fin d × Fin d,
                  ‖(if k = q.1 ∧ k ∈ S then (1 : ℂ) else 0) *
                    (if l = q.2 ∧ l ∈ S then 1 else 0) -
                   (if k = q.2 ∧ k ∈ S then 1 else 0) *
                    (if l = q.1 ∧ l ∈ S then 1 else 0)‖ ^ 2) =
                  ∑ q ∈ ({(k, l), (l, k)} : Finset (Fin d × Fin d)),
                    ‖(if k = q.1 ∧ k ∈ S then (1 : ℂ) else 0) *
                      (if l = q.2 ∧ l ∈ S then 1 else 0) -
                     (if k = q.2 ∧ k ∈ S then 1 else 0) *
                      (if l = q.1 ∧ l ∈ S then 1 else 0)‖ ^ 2 := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun ⟨m, n⟩ _ hnot => ?_
                simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
                have h1 : ¬(k = m ∧ l = n) := fun h => hnot.1 ⟨h.1.symm, h.2.symm⟩
                have h2 : ¬(k = n ∧ l = m) := fun h => hnot.2 ⟨h.2.symm, h.1.symm⟩
                by_cases hkm : k = m <;> by_cases hln : l = n <;>
                  by_cases hkn : k = n <;> by_cases hlm : l = m <;> simp_all
              rw [hsplit, Finset.sum_pair (by intro h; exact hkl (Prod.mk.inj h).1)]
              simp [hkS, hlS, hkl, Ne.symm hkl]
              norm_num
          · simp [hlS]
        · simp [hkS]
      simp_rw [hinner]
      rw [Fintype.sum_prod_type]
      have hrow : ∀ k : Fin d,
          (∑ l : Fin d, if k ∈ S ∧ l ∈ S ∧ k ≠ l then (2 : ℝ) else 0) =
          if k ∈ S then 2 * ((S.card : ℝ) - 1) else 0 := by
        intro k
        by_cases hkS : k ∈ S
        · simp only [hkS, true_and, ↓reduceIte]
          have hflt : (∑ l : Fin d, if l ∈ S ∧ k ≠ l then (2 : ℝ) else 0) =
              ∑ l ∈ S.erase k, (2 : ℝ) := by
            rw [← Finset.sum_filter]
            congr 1; ext l
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_comm,
              and_comm]
          rw [hflt, Finset.sum_const, Finset.card_erase_of_mem hkS, nsmul_eq_mul]
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨k, hkS⟩
          rw [Nat.cast_sub hpos, Nat.cast_one]
          ring
        · simp [hkS]
      simp_rw [hrow]
      rw [← Finset.sum_filter]
      have hfltS : Finset.univ.filter (fun k : Fin d => k ∈ S) = S := by
        ext k; simp
      rw [hfltS, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum]
    have hch : 2 * (Nat.choose S.card 2 : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
      rw [Nat.choose_two_right]
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · simp [h0]
      · have h2 : 2 ∣ S.card * (S.card - 1) := (Nat.even_mul_pred_self S.card).two_dvd
        have hcast : ((S.card * (S.card - 1) / 2 : ℕ) : ℝ) * 2 =
            ((S.card * (S.card - 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel h2
        rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one] at hcast
        linarith
    linarith
  have hD2 : D2 S.card (slaterState S) = 0 := by
    unfold D2; rw [hP2]; ring
  exact ⟨hunit, hnpart, hocc, hP1, hDelta1, hP2, hD2, hLcum⟩

/-! ### Proposition 2.1: Explicit `N = 4, d = 8` uniform AGP obstruction -/

private theorem creat_creat_vac {d : ℕ} (i j : Fin d) (S : Finset (Fin d)) :
    creat i (creat j (vacuum d)) S =
      if i < j ∧ S = {i, j} then 1
      else if j < i ∧ S = {i, j} then -1
      else 0 := by
  unfold creat vacuum slaterState
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases hi : i ∈ S
    · by_cases hj : j ∈ S.erase i
      · have hEr : (S.erase i).erase j = ∅ ↔ S = {i, j} := by
          constructor
          · intro h
            ext x
            have hx : x ∈ (S.erase i).erase j ↔ False := by simp [h]
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            constructor
            · intro hxS
              by_cases hxi : x = i
              · exact Or.inl hxi
              · by_cases hxj : x = j
                · exact Or.inr hxj
                · exact absurd ⟨hxj, hxi, hxS⟩ hx.mp
            · rintro (rfl | rfl)
              · exact hi
              · exact (Finset.mem_erase.mp hj).2
          · rintro rfl
            ext x; simp [hij.ne]
        by_cases hS : S = {i, j}
        · subst hS
          have her1 : ({i, j} : Finset (Fin d)).erase i = {j} := by
            ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨h ▸ hij.ne', Or.inr h⟩⟩
          have her2 : ({j} : Finset (Fin d)).erase j = ∅ := by ext x; simp
          simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte, her1,
            her2, hij, and_self]
          unfold jwSign
          have hflt : ({j} : Finset (Fin d)).filter (· < i) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and, not_lt]
            rintro rfl; exact le_of_lt hij
          simp [hflt]
        · have hne : (S.erase i).erase j ≠ ∅ := fun h => hS (hEr.mp h)
          simp [hi, hj, hne, hS, hij.not_gt]
      · have hne : S ≠ {i, j} := by
          rintro rfl
          exact hj (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)
        simp [hi, hj, hne]
    · have hne : S ≠ {i, j} := by rintro rfl; exact hi (Finset.mem_insert_self i _)
      simp [hi, hne]
  · by_cases hi : i ∈ S <;> simp [hi]
  · by_cases hi : i ∈ S
    · by_cases hj : j ∈ S.erase i
      · have hEr : (S.erase i).erase j = ∅ ↔ S = {i, j} := by
          constructor
          · intro h
            ext x
            have hx : x ∈ (S.erase i).erase j ↔ False := by simp [h]
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            constructor
            · intro hxS
              by_cases hxi : x = i
              · exact Or.inl hxi
              · by_cases hxj : x = j
                · exact Or.inr hxj
                · exact absurd ⟨hxj, hxi, hxS⟩ hx.mp
            · rintro (rfl | rfl)
              · exact hi
              · exact (Finset.mem_erase.mp hj).2
          · rintro rfl
            ext x; simp [hji.ne']
        by_cases hS : S = {i, j}
        · subst hS
          have her1 : ({i, j} : Finset (Fin d)).erase i = {j} := by
            ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨h ▸ hji.ne, Or.inr h⟩⟩
          have her2 : ({j} : Finset (Fin d)).erase j = ∅ := by ext x; simp
          simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte, her1,
            her2, hji, hji.not_gt, false_and, and_self]
          unfold jwSign
          have hflt : ({j} : Finset (Fin d)).filter (· < i) = {j} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hji⟩⟩
          simp [hflt]
        · have hne : (S.erase i).erase j ≠ ∅ := fun h => hS (hEr.mp h)
          simp [hi, hj, hne, hS, hji.not_gt]
      · have hne : S ≠ {i, j} := by
          rintro rfl
          exact hj (Finset.mem_erase.mpr ⟨hji.ne, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)
        simp [hi, hj, hne]
    · have hne : S ≠ {i, j} := by rintro rfl; exact hi (Finset.mem_insert_self i _)
      simp [hi, hne]

private theorem pairAmp_eq {d : ℕ} (φ : Fock d) (i j : Fin d) :
    pairAmp φ (i, j) =
      if i < j then φ {i, j}
      else if j < i then -φ {i, j}
      else 0 := by
  unfold pairAmp fockInner
  simp_rw [creat_creat_vac]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [Finset.sum_eq_single ({i, j} : Finset (Fin d))]
    · simp [hij]
    · intro T _ hT; simp [hT]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp
  · rw [Finset.sum_eq_single ({i, j} : Finset (Fin d))]
    · simp [hji, hji.not_gt]
    · intro T _ hT; simp [hT]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem pairAmp_swap {d : ℕ} (φ : Fock d) (p : Fin d × Fin d) :
    pairAmp φ (p.2, p.1) = -pairAmp φ p := by
  rcases p with ⟨i, j⟩
  rw [pairAmp_eq, pairAmp_eq, Finset.pair_comm]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.not_gt]
  · simp
  · simp [hji, hji.not_gt]

private theorem sum_pairAmp_inner {d : ℕ} (φ ψ : Fock d)
    (hφ : IsNParticle d 2 φ) :
    (∑ p : Fin d × Fin d, starRingEnd ℂ (pairAmp φ p) * pairAmp ψ p) =
      2 * fockInner φ ψ := by
  have h1 : ∀ S : Finset (Fin d), S.card = 2 →
      (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => ({p.1, p.2} : Finset (Fin d)) = S ∧ p.1 ≠ p.2),
        starRingEnd ℂ (pairAmp φ p) * pairAmp ψ p) =
      2 * (starRingEnd ℂ (φ S) * ψ S) := by
    intro S hcard
    rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
    have hflt : Finset.univ.filter (fun p : Fin d × Fin d =>
        ({p.1, p.2} : Finset (Fin d)) = {a, b} ∧ p.1 ≠ p.2) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨heq, hxy⟩
        have hx : x ∈ ({a, b} : Finset (Fin d)) := heq ▸ Finset.mem_insert_self x _
        have hy : y ∈ ({a, b} : Finset (Fin d)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨rfl, hab⟩
        · exact ⟨Finset.pair_comm x y, hab.symm⟩
    rw [hflt, Finset.sum_pair (by intro h; exact hab (Prod.mk.inj h).1)]
    rw [pairAmp_swap φ (a, b), pairAmp_swap ψ (a, b)]
    rw [pairAmp_eq, pairAmp_eq]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · simp [hlt]; ring
    · simp [hgt, hgt.not_gt]; ring
  have hpart : (∑ p : Fin d × Fin d, starRingEnd ℂ (pairAmp φ p) * pairAmp ψ p) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
        ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d =>
          ({p.1, p.2} : Finset (Fin d)) = S ∧ p.1 ≠ p.2),
          starRingEnd ℂ (pairAmp φ p) * pairAmp ψ p := by
    have hdiag : (∑ p : Fin d × Fin d, starRingEnd ℂ (pairAmp φ p) * pairAmp ψ p) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≠ p.2),
          starRingEnd ℂ (pairAmp φ p) * pairAmp ψ p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
      by_cases hxy : x = y
      · subst hxy; simp [pairAmp_eq]
      · simp [hxy]
    rw [hdiag]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin d × Fin d => ({p.1, p.2} : Finset (Fin d)))
      (t := Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2))]
    · refine Finset.sum_congr rfl fun S _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp [and_comm]
    · intro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact Finset.card_pair hp
  rw [hpart]
  have h2 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d =>
        ({p.1, p.2} : Finset (Fin d)) = S ∧ p.1 ≠ p.2),
        starRingEnd ℂ (pairAmp φ p) * pairAmp ψ p) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => S.card = 2),
        2 * (starRingEnd ℂ (φ S) * ψ S) :=
    Finset.sum_congr rfl fun S hS => h1 S (Finset.mem_filter.mp hS).2
  rw [h2, ← Finset.mul_sum]
  congr 1
  unfold fockInner
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hc : S.card = 2
  · simp [hc]
  · simp [hc, hφ S hc]

private def agpPairIdx (i : Fin 8) : Fin 4 := ⟨i.val / 2, by omega⟩

private def agpPartner (i : Fin 8) : Fin 8 :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by split_ifs <;> omega⟩

private theorem agpPair_mem_iff (r : Fin 4) (i : Fin 8) :
    i ∈ agpPair r ↔ agpPairIdx i = r := by
  unfold agpPair agpPairIdx
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  omega

private theorem agpPair_injective : Function.Injective agpPair := by
  intro r s h
  have hmem : (⟨2 * r.val, by omega⟩ : Fin 8) ∈ agpPair s := by
    rw [← h]; unfold agpPair; simp
  rw [agpPair_mem_iff] at hmem
  unfold agpPairIdx at hmem
  ext; simp only [Fin.ext_iff] at hmem; omega

private theorem agpPair_disjoint {r s : Fin 4} (hrs : r ≠ s) :
    Disjoint (agpPair r) (agpPair s) := by
  rw [Finset.disjoint_left]
  intro i hir his
  rw [agpPair_mem_iff] at hir his
  exact hrs (hir.symm.trans his)

private theorem agpPair_card (r : Fin 4) : (agpPair r).card = 2 := by
  unfold agpPair
  refine Finset.card_pair ?_
  intro h; simp only [Fin.ext_iff] at h; omega

private theorem agp48Geminal_props :
    IsUnitState agp48Geminal ∧ IsNParticle 8 2 agp48Geminal := by
  constructor
  · unfold IsUnitState fockNormSq agp48Geminal
    have hflt : Finset.univ.filter (fun S : Finset (Fin 8) => ∃ r : Fin 4, S = agpPair r) =
        Finset.univ.image agpPair := by
      ext S; simp [eq_comm]
    have h1 : (∑ S : Finset (Fin 8), ‖if ∃ r : Fin 4, S = agpPair r then (1 / 2 : ℂ) else 0‖ ^ 2) =
        ∑ S ∈ Finset.univ.image agpPair, ‖(1 / 2 : ℂ)‖ ^ 2 := by
      rw [← hflt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> simp
    rw [h1, Finset.sum_image (fun r _ s _ h => agpPair_injective h), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnorm : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num
    rw [hnorm]; norm_num
  · intro S hcard
    unfold agp48Geminal
    have hno : ¬∃ r : Fin 4, S = agpPair r := by
      rintro ⟨r, rfl⟩; exact hcard (agpPair_card r)
    simp [hno]

private theorem agp48State_props :
    IsUnitState agp48State ∧ IsNParticle 8 4 agp48State := by
  have hunion_card : ∀ r s : Fin 4, r < s → (agpPair r ∪ agpPair s).card = 4 := by
    intro r s hrs
    rw [Finset.card_union_of_disjoint (agpPair_disjoint hrs.ne), agpPair_card, agpPair_card]
  have hunion_inj : ∀ r₁ s₁ r₂ s₂ : Fin 4, r₁ < s₁ → r₂ < s₂ →
      agpPair r₁ ∪ agpPair s₁ = agpPair r₂ ∪ agpPair s₂ → r₁ = r₂ ∧ s₁ = s₂ := by
    intro r₁ s₁ r₂ s₂ h1 h2 heq
    have hm1 : (⟨2 * r₁.val, by omega⟩ : Fin 8) ∈ agpPair r₂ ∪ agpPair s₂ := by
      rw [← heq]; apply Finset.mem_union_left; unfold agpPair; simp
    have hm2 : (⟨2 * s₁.val, by omega⟩ : Fin 8) ∈ agpPair r₂ ∪ agpPair s₂ := by
      rw [← heq]; apply Finset.mem_union_right; unfold agpPair; simp
    simp only [Finset.mem_union, agpPair_mem_iff, agpPairIdx, Fin.ext_iff] at hm1 hm2
    have hlt1 : r₁.val < s₁.val := h1
    have hlt2 : r₂.val < s₂.val := h2
    constructor <;> ext <;> omega
  constructor
  · unfold IsUnitState fockNormSq agp48State
    let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p => p.1 < p.2)
    have hcard_pairs : pairs.card = 6 := by decide
    have hflt : Finset.univ.filter (fun S : Finset (Fin 8) =>
        ∃ r s : Fin 4, r < s ∧ S = agpPair r ∪ agpPair s) =
        pairs.image (fun p => agpPair p.1 ∪ agpPair p.2) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, pairs,
        Prod.exists]
      constructor
      · rintro ⟨r, s, hrs, rfl⟩; exact ⟨r, s, hrs, rfl⟩
      · rintro ⟨r, s, hrs, rfl⟩; exact ⟨r, s, hrs, rfl⟩
    have h1 : (∑ S : Finset (Fin 8),
        ‖if ∃ r s : Fin 4, r < s ∧ S = agpPair r ∪ agpPair s then
            (1 / (Real.sqrt 6 : ℂ)) else 0‖ ^ 2) =
        ∑ S ∈ pairs.image (fun p => agpPair p.1 ∪ agpPair p.2),
          ‖(1 / (Real.sqrt 6 : ℂ))‖ ^ 2 := by
      rw [← hflt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> simp
    rw [h1, Finset.sum_image]
    · have hnorm : ‖(1 / (Real.sqrt 6 : ℂ))‖ ^ 2 = (1 / 6 : ℝ) := by
        rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 6),
          div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      rw [Finset.sum_const, hcard_pairs, nsmul_eq_mul, hnorm]
      norm_num
    · rintro ⟨r₁, s₁⟩ h1 ⟨r₂, s₂⟩ h2 heq
      have h1' : r₁ < s₁ := (Finset.mem_filter.mp h1).2
      have h2' : r₂ < s₂ := (Finset.mem_filter.mp h2).2
      rcases hunion_inj r₁ s₁ r₂ s₂ h1' h2' heq with ⟨rfl, rfl⟩
      rfl
  · intro S hcard
    unfold agp48State
    have hno : ¬∃ r s : Fin 4, r < s ∧ S = agpPair r ∪ agpPair s := by
      rintro ⟨r, s, hrs, rfl⟩; exact hcard (hunion_card r s hrs)
    simp [hno]

private theorem pairAmp_agp48Geminal (p : Fin 8 × Fin 8) :
    pairAmp agp48Geminal p =
      if agpPairIdx p.1 = agpPairIdx p.2 ∧ p.1 < p.2 then (1 / 2 : ℂ)
      else if agpPairIdx p.1 = agpPairIdx p.2 ∧ p.2 < p.1 then -(1 / 2 : ℂ)
      else 0 := by
  rcases p with ⟨i, j⟩
  rw [pairAmp_eq]
  unfold agp48Geminal
  have hpair_eq : ∀ a b : Fin 8, a < b →
      ((∃ r : Fin 4, ({a, b} : Finset (Fin 8)) = agpPair r) ↔ agpPairIdx a = agpPairIdx b) := by
    intro a b hab
    constructor
    · rintro ⟨r, hr⟩
      have ha : a ∈ agpPair r := hr ▸ Finset.mem_insert_self a _
      have hb : b ∈ agpPair r := hr ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      rw [agpPair_mem_iff] at ha hb
      exact ha.trans hb.symm
    · intro hidx
      refine ⟨agpPairIdx a, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, agpPair_mem_iff, agpPairIdx, Fin.ext_iff] at hidx ⊢
      have hlt : a.val < b.val := hab
      omega
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij, hij.not_gt, ↓reduceIte, and_true, and_false]
    by_cases h : agpPairIdx i = agpPairIdx j
    · simp [h, (hpair_eq i j hij).mpr h]
    · simp [h, mt (hpair_eq i j hij).mp h]
  · simp
  · rw [Finset.pair_comm]
    simp only [hji, hji.not_gt, ↓reduceIte, and_true, and_false]
    by_cases h : agpPairIdx i = agpPairIdx j
    · simp [h, (hpair_eq j i hji).mpr h.symm]
    · simp [h, mt (hpair_eq j i hji).mp (Ne.symm h)]

private theorem annih_agp48State_same_pair {i j : Fin 8}
    (hij : i < j) (hsame : agpPairIdx i = agpPairIdx j) (S : Finset (Fin 8)) :
    annih j (annih i agp48State) S =
      if ∃ t : Fin 4, t ≠ agpPairIdx i ∧ S = agpPair t then
        (1 / (Real.sqrt 6 : ℂ))
      else 0 := by
  have hpair_ij : ({i, j} : Finset (Fin 8)) = agpPair (agpPairIdx i) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, agpPair_mem_iff, agpPairIdx, Fin.ext_iff] at hsame ⊢
    have : i.val < j.val := hij
    omega
  unfold annih agp48State
  by_cases hjS : j ∈ S
  · have hno : ¬∃ t : Fin 4, t ≠ agpPairIdx i ∧ S = agpPair t := by
      rintro ⟨t, htr, rfl⟩
      rw [agpPair_mem_iff] at hjS
      exact htr (hjS.symm.trans hsame.symm)
    simp only [hjS, hno, ↓reduceIte]
  · by_cases hiS : i ∈ insert j S
    · have hiS' : i ∈ S := (Finset.mem_insert.mp hiS).resolve_left hij.ne
      have hno : ¬∃ t : Fin 4, t ≠ agpPairIdx i ∧ S = agpPair t := by
        rintro ⟨t, htr, rfl⟩
        rw [agpPair_mem_iff] at hiS'
        exact htr hiS'.symm
      simp only [hjS, hiS, hno, ↓reduceIte, mul_zero]
    · have hiS' : i ∉ S := fun h => hiS (Finset.mem_insert_of_mem h)
      have hcond : (∃ a b : Fin 4, a < b ∧ insert i (insert j S) = agpPair a ∪ agpPair b) ↔
          ∃ t : Fin 4, t ≠ agpPairIdx i ∧ S = agpPair t := by
        constructor
        · rintro ⟨a, b, hab, heq⟩
          have hir : i ∈ agpPair a ∪ agpPair b := heq ▸ Finset.mem_insert_self i _
          simp only [Finset.mem_union, agpPair_mem_iff] at hir
          have hsub : insert i (insert j S) = agpPair (agpPairIdx i) ∪ S := by
            rw [← hpair_ij]; ext x; simp
          have hdisj_rS : Disjoint (agpPair (agpPairIdx i)) S := by
            rw [Finset.disjoint_left]; intro x hx hxS
            rw [← hpair_ij, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hiS' hxS
            · exact hjS hxS
          rcases hir with hra | hrb
          · refine ⟨b, (hra ▸ hab).ne', ?_⟩
            have heq' : agpPair (agpPairIdx i) ∪ S = agpPair (agpPairIdx i) ∪ agpPair b := by
              rw [← hsub, heq, ← hra]
            ext x
            have hmem := Finset.ext_iff.mp heq' x
            simp only [Finset.mem_union] at hmem
            have hdb := agpPair_disjoint (hra ▸ hab).ne
            constructor
            · intro hxS
              have hnr : x ∉ agpPair (agpPairIdx i) := Finset.disjoint_right.mp hdisj_rS hxS
              exact (hmem.mp (Or.inr hxS)).resolve_left hnr
            · intro hxb
              have hnr : x ∉ agpPair (agpPairIdx i) := Finset.disjoint_right.mp hdb hxb
              exact (hmem.mpr (Or.inr hxb)).resolve_left hnr
          · refine ⟨a, (hrb ▸ hab).ne, ?_⟩
            have heq' : agpPair (agpPairIdx i) ∪ S = agpPair (agpPairIdx i) ∪ agpPair a := by
              rw [← hsub, heq, ← hrb, Finset.union_comm]
            ext x
            have hmem := Finset.ext_iff.mp heq' x
            simp only [Finset.mem_union] at hmem
            have hda := agpPair_disjoint (hrb ▸ hab).ne'
            constructor
            · intro hxS
              have hnr : x ∉ agpPair (agpPairIdx i) := Finset.disjoint_right.mp hdisj_rS hxS
              exact (hmem.mp (Or.inr hxS)).resolve_left hnr
            · intro hxa
              have hnr : x ∉ agpPair (agpPairIdx i) := Finset.disjoint_right.mp hda hxa
              exact (hmem.mpr (Or.inr hxa)).resolve_left hnr
        · rintro ⟨t, htr, rfl⟩
          have hsub : insert i (insert j (agpPair t)) = agpPair (agpPairIdx i) ∪ agpPair t := by
            rw [← hpair_ij]; ext x; simp
          rcases lt_or_gt_of_ne htr with hlt | hgt
          · exact ⟨t, agpPairIdx i, hlt, by rw [hsub, Finset.union_comm]⟩
          · exact ⟨agpPairIdx i, t, hgt, hsub⟩
      simp only [hjS, hiS, ↓reduceIte]
      by_cases hex : ∃ t : Fin 4, t ≠ agpPairIdx i ∧ S = agpPair t
      · simp only [hex, hcond.mpr hex, ↓reduceIte]
        rcases hex with ⟨t, htr, rfl⟩
        have hflt_even : ∀ k : Fin 8, agpPairIdx k = agpPairIdx i →
            Even ((agpPair t).filter (· < k)).card := by
          intro k hk
          rcases lt_or_gt_of_ne htr with hlt | hgt
          · have : (agpPair t).filter (· < k) = agpPair t := by
              ext x; simp only [Finset.mem_filter, agpPair_mem_iff]
              constructor
              · exact fun h => h.1
              · intro hx
                refine ⟨hx, ?_⟩
                have hx' : x.val / 2 = t.val := congrArg Fin.val hx
                have hk' : k.val / 2 = i.val / 2 := congrArg Fin.val hk
                have hlt' : t.val < i.val / 2 := hlt
                change x.val < k.val; omega
            rw [this, agpPair_card]; exact ⟨1, rfl⟩
          · have : (agpPair t).filter (· < k) = ∅ := by
              ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
              intro hx
              rw [agpPair_mem_iff] at hx
              have hx' : x.val / 2 = t.val := congrArg Fin.val hx
              have hk' : k.val / 2 = i.val / 2 := congrArg Fin.val hk
              have hgt' : i.val / 2 < t.val := hgt
              change k.val ≤ x.val; omega
            rw [this]; simp
        have hs1 : jwSign (agpPair t) j = 1 := by
          unfold jwSign
          rcases hflt_even j hsame.symm with ⟨m, hm⟩
          rw [hm, ← two_mul, pow_mul]; norm_num
        have hs2 : jwSign (insert j (agpPair t)) i = 1 := by
          rw [jwSign_insert_of_ge (le_of_lt hij)]
          unfold jwSign
          rcases hflt_even i rfl with ⟨m, hm⟩
          rw [hm, ← two_mul, pow_mul]; norm_num
        rw [hs1, hs2, one_mul, one_mul]
      · simp only [hex, mt hcond.mp hex, ↓reduceIte, mul_zero]

private theorem annih_agp48State_diff_pair_supp {i j : Fin 8}
    (hdiff : agpPairIdx i ≠ agpPairIdx j) (S : Finset (Fin 8)) :
    (annih j (annih i agp48State) S ≠ 0 ↔ S = {agpPartner i, agpPartner j}) ∧
    (S = {agpPartner i, agpPartner j} → ‖annih j (annih i agp48State) S‖ ^ 2 = 1 / 6) := by
  have hdiff' : i.val / 2 ≠ j.val / 2 := by
    intro h; exact hdiff (Fin.ext h)
  have hpart_ne : agpPartner i ≠ i ∧ agpPartner j ≠ j ∧
      agpPartner i ≠ j ∧ agpPartner j ≠ i := by
    unfold agpPartner
    simp only [ne_eq, Fin.ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> omega)
  have hpair_eq : ∀ k : Fin 8, agpPair (agpPairIdx k) = {k, agpPartner k} := by
    intro k
    ext x
    simp only [agpPair_mem_iff, Finset.mem_insert, Finset.mem_singleton, agpPairIdx, agpPartner,
      Fin.ext_iff]
    split_ifs <;> omega
  have hsupp : ∀ T : Finset (Fin 8),
      (j ∉ T ∧ i ∉ insert j T ∧
        ∃ a b : Fin 4, a < b ∧ insert i (insert j T) = agpPair a ∪ agpPair b) ↔
      T = {agpPartner i, agpPartner j} := by
    intro T
    constructor
    · rintro ⟨hjT, hiT, a, b, hab, heq⟩
      have hiT' : i ∉ T := fun h => hiT (Finset.mem_insert_of_mem h)
      have him : i ∈ agpPair a ∪ agpPair b := heq ▸ Finset.mem_insert_self i _
      have hjm : j ∈ agpPair a ∪ agpPair b :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self j T)
      simp only [Finset.mem_union, agpPair_mem_iff] at him hjm
      have hU : agpPair a ∪ agpPair b = agpPair (agpPairIdx i) ∪ agpPair (agpPairIdx j) := by
        rcases him with ha | hb <;> rcases hjm with ja | jb
        · exact absurd (ha.trans ja.symm) hdiff
        · rw [ha, jb]
        · rw [hb, ja, Finset.union_comm]
        · exact absurd (hb.trans jb.symm) hdiff
      rw [hU, hpair_eq i, hpair_eq j] at heq
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
      constructor
      · intro hxT
        have hxi : x ≠ i := fun h => hiT' (h ▸ hxT)
        have hxj : x ≠ j := fun h => hjT (h ▸ hxT)
        rcases hx.mp (Or.inr (Or.inr hxT)) with (rfl | rfl) | (rfl | rfl)
        · exact absurd rfl hxi
        · exact Or.inl rfl
        · exact absurd rfl hxj
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · rcases hx.mpr (Or.inl (Or.inr rfl)) with h | h | h
          · exact absurd h hpart_ne.1
          · exact absurd h hpart_ne.2.2.1
          · exact h
        · rcases hx.mpr (Or.inr (Or.inr rfl)) with h | h | h
          · exact absurd h hpart_ne.2.2.2
          · exact absurd h hpart_ne.2.1
          · exact h
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · simp [hpart_ne.2.1.symm, hpart_ne.2.2.1.symm]
      · simp [hpart_ne.1.symm, hpart_ne.2.2.2.symm,
          (show i ≠ j from fun h => hdiff (congrArg agpPairIdx h))]
      · have hset : insert i (insert j ({agpPartner i, agpPartner j} : Finset (Fin 8))) =
            agpPair (agpPairIdx i) ∪ agpPair (agpPairIdx j) := by
          rw [hpair_eq i, hpair_eq j]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
        rcases lt_or_gt_of_ne hdiff with hlt | hgt
        · exact ⟨agpPairIdx i, agpPairIdx j, hlt, hset⟩
        · exact ⟨agpPairIdx j, agpPairIdx i, hgt, by rw [hset, Finset.union_comm]⟩
  have hval : annih j (annih i agp48State) S =
      if S = {agpPartner i, agpPartner j} then
        jwSign S j * (jwSign (insert j S) i * (1 / (Real.sqrt 6 : ℂ)))
      else 0 := by
    unfold annih agp48State
    by_cases hS : S = {agpPartner i, agpPartner j}
    · rcases (hsupp S).mpr hS with ⟨hjS, hiS, hex⟩
      subst hS
      simp only [hjS, hiS, hex, ↓reduceIte]
    · simp only [hS, ↓reduceIte]
      by_cases hjS : j ∈ S
      · simp [hjS]
      · by_cases hiS : i ∈ insert j S
        · simp [hjS, hiS]
        · have hno : ¬∃ a b : Fin 4, a < b ∧ insert i (insert j S) = agpPair a ∪ agpPair b :=
            fun hex => hS ((hsupp S).mp ⟨hjS, hiS, hex⟩)
          simp [hjS, hiS, hno]
  rw [hval]
  constructor
  · by_cases hS : S = {agpPartner i, agpPartner j}
    · subst hS
      simp only [↓reduceIte, iff_true]
      have hnz1 : jwSign {agpPartner i, agpPartner j} j ≠ 0 := by
        intro h; have := jwSign_norm {agpPartner i, agpPartner j} j; simp [h] at this
      have hnz2 : jwSign (insert j {agpPartner i, agpPartner j}) i ≠ 0 := by
        intro h; have := jwSign_norm (insert j {agpPartner i, agpPartner j}) i; simp [h] at this
      have hnz3 : (1 / (Real.sqrt 6 : ℂ)) ≠ 0 := by
        have hpos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
        simp [hpos.ne']
      exact mul_ne_zero hnz1 (mul_ne_zero hnz2 hnz3)
    · simp [hS]
  · intro hS
    simp only [hS, ↓reduceIte]
    rw [norm_mul, norm_mul, jwSign_norm, jwSign_norm, one_mul, one_mul,
      norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 6),
      div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private theorem Hmat_agp48State (p q : Fin 8 × Fin 8) :
    Hmat agp48State p q =
      (1 / 6 : ℂ) * ((if p = q then 1 else 0) - (if p = (q.2, q.1) then 1 else 0)) +
      (4 / 3 : ℂ) * (starRingEnd ℂ (pairAmp agp48Geminal p) * pairAmp agp48Geminal q) := by
  have hantiL : ∀ a b : Fin 8, ∀ r : Fin 8 × Fin 8,
      Hmat agp48State (b, a) r = -Hmat agp48State (a, b) r := by
    intro a b ⟨m, n⟩
    unfold Hmat fockInner
    dsimp only
    have hfun : ∀ S, annih a (annih b agp48State) S = -annih b (annih a agp48State) S := fun S => by
      have h := car_annih_annih a b agp48State S; linear_combination h
    simp_rw [hfun, map_neg, neg_mul, Finset.sum_neg_distrib]
  have hantiR : ∀ r : Fin 8 × Fin 8, ∀ a b : Fin 8,
      Hmat agp48State r (b, a) = -Hmat agp48State r (a, b) := by
    intro ⟨k, l⟩ a b
    unfold Hmat fockInner
    dsimp only
    have hfun : ∀ S, annih a (annih b agp48State) S = -annih b (annih a agp48State) S := fun S => by
      have h := car_annih_annih a b agp48State S; linear_combination h
    simp_rw [hfun, mul_neg, Finset.sum_neg_distrib]
  have hmain : ∀ k l m n : Fin 8, k < l → m < n →
      Hmat agp48State (k, l) (m, n) =
        (1 / 6 : ℂ) * (if (k, l) = (m, n) then 1 else 0) +
        (4 / 3 : ℂ) * (starRingEnd ℂ (pairAmp agp48Geminal (k, l)) * pairAmp agp48Geminal (m, n)) := by
    intro k l m n hkl hmn
    by_cases h1 : agpPairIdx k = agpPairIdx l
    · by_cases h2 : agpPairIdx m = agpPairIdx n
      · unfold Hmat fockInner
        dsimp only
        simp_rw [annih_agp48State_same_pair hkl h1, annih_agp48State_same_pair hmn h2]
        have hflt : (∑ S : Finset (Fin 8),
            starRingEnd ℂ (if ∃ t : Fin 4, t ≠ agpPairIdx k ∧ S = agpPair t then (1 / (Real.sqrt 6 : ℂ)) else 0) *
            (if ∃ t : Fin 4, t ≠ agpPairIdx m ∧ S = agpPair t then (1 / (Real.sqrt 6 : ℂ)) else 0)) =
            ∑ t ∈ Finset.univ.filter (fun t : Fin 4 => t ≠ agpPairIdx k ∧ t ≠ agpPairIdx m),
              (1 / 6 : ℂ) := by
          have hsub : Finset.univ.filter (fun S : Finset (Fin 8) =>
              (∃ t : Fin 4, t ≠ agpPairIdx k ∧ S = agpPair t) ∧
              (∃ t : Fin 4, t ≠ agpPairIdx m ∧ S = agpPair t)) =
              (Finset.univ.filter (fun t : Fin 4 => t ≠ agpPairIdx k ∧ t ≠ agpPairIdx m)).image agpPair := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, heq⟩⟩
              have := agpPair_injective heq
              subst this
              exact ⟨t₁, ⟨ht₁, ht₂⟩, rfl⟩
            · rintro ⟨t, ⟨ht₁, ht₂⟩, rfl⟩
              exact ⟨⟨t, ht₁, rfl⟩, ⟨t, ht₂, rfl⟩⟩
          have hstep : (∑ S : Finset (Fin 8),
              starRingEnd ℂ (if ∃ t : Fin 4, t ≠ agpPairIdx k ∧ S = agpPair t then (1 / (Real.sqrt 6 : ℂ)) else 0) *
              (if ∃ t : Fin 4, t ≠ agpPairIdx m ∧ S = agpPair t then (1 / (Real.sqrt 6 : ℂ)) else 0)) =
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 8) =>
                (∃ t : Fin 4, t ≠ agpPairIdx k ∧ S = agpPair t) ∧
                (∃ t : Fin 4, t ≠ agpPairIdx m ∧ S = agpPair t)),
                (starRingEnd ℂ (1 / (Real.sqrt 6 : ℂ)) * (1 / (Real.sqrt 6 : ℂ))) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun S _ => ?_
            by_cases ha : ∃ t : Fin 4, t ≠ agpPairIdx k ∧ S = agpPair t <;>
              by_cases hb : ∃ t : Fin 4, t ≠ agpPairIdx m ∧ S = agpPair t <;>
              simp [ha, hb]
          rw [hstep, hsub, Finset.sum_image (fun r _ s _ h => agpPair_injective h)]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hsq : (Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ) = 6 := by
            norm_cast; exact Real.mul_self_sqrt (by norm_num)
          simp only [map_div₀, map_one, Complex.conj_ofReal]
          rw [div_mul_div_comm, one_mul, hsq]
        rw [hflt, Finset.sum_const, nsmul_eq_mul, pairAmp_agp48Geminal, pairAmp_agp48Geminal]
        have hpa1 : (if agpPairIdx k = agpPairIdx l ∧ k < l then (1 / 2 : ℂ)
            else if agpPairIdx k = agpPairIdx l ∧ l < k then -(1 / 2 : ℂ) else 0) = (1 / 2 : ℂ) := by
          simp [h1, hkl]
        have hpa2 : (if agpPairIdx m = agpPairIdx n ∧ m < n then (1 / 2 : ℂ)
            else if agpPairIdx m = agpPairIdx n ∧ n < m then -(1 / 2 : ℂ) else 0) = (1 / 2 : ℂ) := by
          simp [h2, hmn]
        rw [hpa1, hpa2]
        have hconj_half : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
          simp only [map_div₀, map_one, map_ofNat]
        rw [hconj_half]
        by_cases hkm : agpPairIdx k = agpPairIdx m
        · have heq_pair : (k, l) = (m, n) := by
            have hk1 : k.val < l.val := hkl
            have hm1 : m.val < n.val := hmn
            have h1' : k.val / 2 = l.val / 2 := congrArg Fin.val h1
            have h2' : m.val / 2 = n.val / 2 := congrArg Fin.val h2
            have hkm' : k.val / 2 = m.val / 2 := congrArg Fin.val hkm
            have hk_m : k = m := Fin.ext (by omega)
            have hl_n : l = n := Fin.ext (by omega)
            rw [hk_m, hl_n]
          have hcard3 : (Finset.univ.filter (fun t : Fin 4 =>
              t ≠ agpPairIdx k ∧ t ≠ agpPairIdx m)).card = 3 := by
            rw [← hkm]
            have : Finset.univ.filter (fun t : Fin 4 => t ≠ agpPairIdx k ∧ t ≠ agpPairIdx k) =
                Finset.univ.erase (agpPairIdx k) := by ext t; simp
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          rw [hcard3]
          simp only [heq_pair, ↓reduceIte]
          norm_num
        · have hne_pair : (k, l) ≠ (m, n) := by
            intro h; exact hkm (congrArg agpPairIdx (Prod.mk.inj h).1)
          have hcard2 : (Finset.univ.filter (fun t : Fin 4 =>
              t ≠ agpPairIdx k ∧ t ≠ agpPairIdx m)).card = 2 := by
            have : Finset.univ.filter (fun t : Fin 4 => t ≠ agpPairIdx k ∧ t ≠ agpPairIdx m) =
                (Finset.univ.erase (agpPairIdx k)).erase (agpPairIdx m) := by
              ext t; simp [and_comm]
            rw [this, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hkm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          rw [hcard2]
          simp only [hne_pair, ↓reduceIte]
          norm_num
      · have hne_pair : (k, l) ≠ (m, n) := by
          intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact h2 h1
        simp only [hne_pair, ↓reduceIte, mul_zero, zero_add]
        rw [pairAmp_agp48Geminal (m, n)]
        simp only [h2, false_and, ↓reduceIte, mul_zero]
        unfold Hmat fockInner
        dsimp only
        refine Finset.sum_eq_zero fun S _ => ?_
        rw [annih_agp48State_same_pair hkl h1 S]
        by_cases hex : ∃ t : Fin 4, t ≠ agpPairIdx k ∧ S = agpPair t
        · have hnotS : S ≠ {agpPartner m, agpPartner n} := by
            rcases hex with ⟨t, _, rfl⟩
            intro heq
            have hm1 : agpPartner m ∈ agpPair t := heq ▸ Finset.mem_insert_self _ _
            have hn1 : agpPartner n ∈ agpPair t :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            rw [agpPair_mem_iff] at hm1 hn1
            have hpm : agpPairIdx (agpPartner m) = agpPairIdx m := by
              unfold agpPairIdx agpPartner; ext; simp only; split_ifs <;> omega
            have hpn : agpPairIdx (agpPartner n) = agpPairIdx n := by
              unfold agpPairIdx agpPartner; ext; simp only; split_ifs <;> omega
            exact h2 (hpm.symm.trans (hm1.trans (hn1.symm.trans hpn)))
          have h0 : annih n (annih m agp48State) S = 0 := by
            by_contra hnz
            exact hnotS ((annih_agp48State_diff_pair_supp h2 S).1.mp hnz)
          simp [h0]
        · simp [hex]
    · rw [pairAmp_agp48Geminal (k, l)]
      simp only [h1, false_and, ↓reduceIte, map_zero, zero_mul, mul_zero, add_zero]
      by_cases h2 : agpPairIdx m = agpPairIdx n
      · have hne_pair : (k, l) ≠ (m, n) := by
          intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact h1 h2
        simp only [hne_pair, ↓reduceIte, mul_zero]
        unfold Hmat fockInner
        dsimp only
        refine Finset.sum_eq_zero fun S _ => ?_
        rw [annih_agp48State_same_pair hmn h2 S]
        by_cases hex : ∃ t : Fin 4, t ≠ agpPairIdx m ∧ S = agpPair t
        · have hnotS : S ≠ {agpPartner k, agpPartner l} := by
            rcases hex with ⟨t, _, rfl⟩
            intro heq
            have hk1 : agpPartner k ∈ agpPair t := heq ▸ Finset.mem_insert_self _ _
            have hl1 : agpPartner l ∈ agpPair t :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            rw [agpPair_mem_iff] at hk1 hl1
            have hpk : agpPairIdx (agpPartner k) = agpPairIdx k := by
              unfold agpPairIdx agpPartner; ext; simp only; split_ifs <;> omega
            have hpl : agpPairIdx (agpPartner l) = agpPairIdx l := by
              unfold agpPairIdx agpPartner; ext; simp only; split_ifs <;> omega
            exact h1 (hpk.symm.trans (hk1.trans (hl1.symm.trans hpl)))
          have h0 : annih l (annih k agp48State) S = 0 := by
            by_contra hnz
            exact hnotS ((annih_agp48State_diff_pair_supp h1 S).1.mp hnz)
          simp [h0]
        · simp [hex]
      · by_cases heq : (k, l) = (m, n)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          simp only [↓reduceIte, mul_one]
          unfold Hmat fockInner
          dsimp only
          rw [Finset.sum_eq_single ({agpPartner k, agpPartner l} : Finset (Fin 8))]
          · have hsq := (annih_agp48State_diff_pair_supp h1 {agpPartner k, agpPartner l}).2 rfl
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hsq]
            norm_num
          · intro S _ hS
            have h0 : annih l (annih k agp48State) S = 0 := by
              by_contra hnz
              exact hS ((annih_agp48State_diff_pair_supp h1 S).1.mp hnz)
            simp [h0]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [heq, ↓reduceIte, mul_zero]
          unfold Hmat fockInner
          dsimp only
          refine Finset.sum_eq_zero fun S _ => ?_
          by_cases hS : S = {agpPartner k, agpPartner l}
          · have hS2 : S ≠ {agpPartner m, agpPartner n} := by
              rw [hS]
              intro heqs
              have hpart_inj : Function.Injective agpPartner := by
                intro a b hab
                unfold agpPartner at hab
                have hval := congrArg Fin.val hab
                simp only at hval
                ext; split_ifs at hval <;> omega
              have h1m : agpPartner k ∈ ({agpPartner m, agpPartner n} : Finset (Fin 8)) :=
                heqs ▸ Finset.mem_insert_self _ _
              have h2m : agpPartner l ∈ ({agpPartner m, agpPartner n} : Finset (Fin 8)) :=
                heqs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
              rcases h1m with hk_m | hk_n <;> rcases h2m with hl_m | hl_n
              · exact hkl.ne (hpart_inj (hk_m.trans hl_m.symm))
              · exact heq (Prod.ext (hpart_inj hk_m) (hpart_inj hl_n))
              · have hkn : k = n := hpart_inj hk_n
                have hlm : l = m := hpart_inj hl_m
                exact absurd (hkn ▸ hlm ▸ hkl) (not_lt.mpr (le_of_lt hmn))
              · exact hkl.ne (hpart_inj (hk_n.trans hl_n.symm))
            have h0 : annih n (annih m agp48State) S = 0 := by
              by_contra hnz
              exact hS2 ((annih_agp48State_diff_pair_supp h2 S).1.mp hnz)
            simp [h0]
          · have h0 : annih l (annih k agp48State) S = 0 := by
              by_contra hnz
              exact hS ((annih_agp48State_diff_pair_supp h1 S).1.mp hnz)
            simp [h0]
  have hdiag_amp : ∀ x : Fin 8, pairAmp agp48Geminal (x, x) = 0 := fun x => by
    rw [pairAmp_eq]; simp
  rcases p with ⟨k, l⟩
  rcases q with ⟨m, n⟩
  rcases lt_trichotomy k l with hkl | rfl | hlk <;>
    rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [hmain k l m n hkl hmn]
    have hnswap : (k, l) ≠ (n, m) := by
      intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hkl hmn
    simp [hnswap]
  · have h0 : Hmat agp48State (k, l) (m, m) = 0 := by
      have := hantiR (k, l) m m; linear_combination this / 2
    rw [h0, hdiag_amp m]
    have hne1 : (k, l) ≠ (m, m) := fun h => hkl.ne ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
    simp [hne1]
  · rw [hantiR (k, l) n m, hmain k l n m hkl hnm]
    have hneq : (k, l) ≠ (m, n) := by
      intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hkl hnm
    rw [pairAmp_swap agp48Geminal (n, m)]
    simp [hneq]; ring
  · have h0 : Hmat agp48State (k, k) (m, n) = 0 := by
      have := hantiL k k (m, n); linear_combination this / 2
    rw [h0, hdiag_amp k]
    have hne1 : (k, k) ≠ (m, n) := fun h => hmn.ne ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
    have hne2 : (k, k) ≠ (n, m) := fun h => hmn.ne' ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
    simp [hne1, hne2]
  · have h0 : Hmat agp48State (k, k) (m, m) = 0 := by
      have := hantiL k k (m, m); linear_combination this / 2
    rw [h0, hdiag_amp k]
    simp
  · have h0 : Hmat agp48State (k, k) (m, n) = 0 := by
      have := hantiL k k (m, n); linear_combination this / 2
    rw [h0, hdiag_amp k]
    have hne1 : (k, k) ≠ (m, n) := fun h => hnm.ne' ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
    have hne2 : (k, k) ≠ (n, m) := fun h => hnm.ne ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
    simp [hne1, hne2]
  · rw [hantiL l k (m, n), hmain l k m n hlk hmn]
    have hneq : (k, l) ≠ (m, n) := by
      intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hlk hmn
    have hsw : ((l, k) = (m, n)) ↔ ((k, l) = (n, m)) := by
      simp [Prod.mk.injEq, and_comm]
    rw [pairAmp_swap agp48Geminal (l, k)]
    simp only [hneq, hsw, ↓reduceIte, map_neg]
    ring
  · have h0 : Hmat agp48State (k, l) (m, m) = 0 := by
      have := hantiR (k, l) m m; linear_combination this / 2
    rw [h0, hdiag_amp m]
    have hne1 : (k, l) ≠ (m, m) := fun h => hlk.ne' ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
    simp [hne1]
  · rw [hantiL l k (m, n), hantiR (l, k) n m, hmain l k n m hlk hnm]
    have hnswap : (k, l) ≠ (n, m) := by
      intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hlk hnm
    have hsw : ((l, k) = (n, m)) ↔ ((k, l) = (m, n)) := by
      simp [Prod.mk.injEq, and_comm]
    rw [pairAmp_swap agp48Geminal (l, k), pairAmp_swap agp48Geminal (n, m)]
    simp only [hnswap, hsw, ↓reduceIte, map_neg]
    ring

private theorem rho2Quad_agp48State (φ : Fock 8) (hφ : IsNParticle 8 2 φ) :
    rho2Quad 4 agp48State φ =
      (1 / 36 : ℂ) * fockInner φ φ +
      (2 / 9 : ℂ) * (starRingEnd ℂ (fockInner agp48Geminal φ) * fockInner agp48Geminal φ) := by
  unfold rho2Quad gamma2Quad
  have hc42 : (Nat.choose 4 2 : ℂ) = 6 := by
    exact_mod_cast (by decide : Nat.choose 4 2 = 6)
  rw [hc42]
  have hsum : (∑ p : Fin 8 × Fin 8, ∑ q : Fin 8 × Fin 8,
      starRingEnd ℂ (pairAmp φ p) * Hmat agp48State q p * pairAmp φ q) =
      (1 / 3 : ℂ) * (∑ p : Fin 8 × Fin 8, starRingEnd ℂ (pairAmp φ p) * pairAmp φ p) +
      (4 / 3 : ℂ) * (∑ p : Fin 8 × Fin 8, starRingEnd ℂ (pairAmp φ p) * pairAmp agp48Geminal p) *
        (∑ q : Fin 8 × Fin 8, starRingEnd ℂ (pairAmp agp48Geminal q) * pairAmp φ q) := by
    have hexp : ∀ p q : Fin 8 × Fin 8,
        starRingEnd ℂ (pairAmp φ p) * Hmat agp48State q p * pairAmp φ q =
        (1 / 6 : ℂ) * (starRingEnd ℂ (pairAmp φ p) * ((if q = p then 1 else 0) -
          (if q = (p.2, p.1) then 1 else 0)) * pairAmp φ q) +
        (4 / 3 : ℂ) * ((starRingEnd ℂ (pairAmp φ p) * pairAmp agp48Geminal p) *
          (starRingEnd ℂ (pairAmp agp48Geminal q) * pairAmp φ q)) := by
      intro p q
      rw [Hmat_agp48State q p]
      ring
    simp_rw [hexp, Finset.sum_add_distrib]
    congr 1
    · have h1 : ∀ p : Fin 8 × Fin 8,
          (∑ q : Fin 8 × Fin 8,
            starRingEnd ℂ (pairAmp φ p) * ((if q = p then (1 : ℂ) else 0) -
              (if q = (p.2, p.1) then 1 else 0)) * pairAmp φ q) =
          2 * (starRingEnd ℂ (pairAmp φ p) * pairAmp φ p) := by
        intro p
        have hsub : ∀ q : Fin 8 × Fin 8,
            starRingEnd ℂ (pairAmp φ p) * ((if q = p then (1 : ℂ) else 0) -
              (if q = (p.2, p.1) then 1 else 0)) * pairAmp φ q =
            (if q = p then starRingEnd ℂ (pairAmp φ p) * pairAmp φ q else 0) -
            (if q = (p.2, p.1) then starRingEnd ℂ (pairAmp φ p) * pairAmp φ q else 0) := by
          intro q; split_ifs <;> ring
        simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp only [↓reduceIte, pairAmp_swap]
        ring
      have h2 : (∑ p : Fin 8 × Fin 8,
          ∑ q : Fin 8 × Fin 8,
            (1 / 6 : ℂ) * (starRingEnd ℂ (pairAmp φ p) * ((if q = p then 1 else 0) -
              (if q = (p.2, p.1) then 1 else 0)) * pairAmp φ q)) =
          (1 / 6 : ℂ) * ∑ p : Fin 8 × Fin 8,
            ∑ q : Fin 8 × Fin 8,
              starRingEnd ℂ (pairAmp φ p) * ((if q = p then 1 else 0) -
                (if q = (p.2, p.1) then 1 else 0)) * pairAmp φ q := by
        symm
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => Finset.mul_sum ..
      rw [h2]
      simp_rw [h1, ← Finset.mul_sum]
      ring
    · have h2 : (∑ p : Fin 8 × Fin 8,
          ∑ q : Fin 8 × Fin 8,
            (4 / 3 : ℂ) * ((starRingEnd ℂ (pairAmp φ p) * pairAmp agp48Geminal p) *
              (starRingEnd ℂ (pairAmp agp48Geminal q) * pairAmp φ q))) =
          (4 / 3 : ℂ) * ∑ p : Fin 8 × Fin 8,
            ∑ q : Fin 8 × Fin 8,
              (starRingEnd ℂ (pairAmp φ p) * pairAmp agp48Geminal p) *
                (starRingEnd ℂ (pairAmp agp48Geminal q) * pairAmp φ q) := by
        symm
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => Finset.mul_sum ..
      rw [h2, mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum ..).symm
  rw [hsum]
  have hv2 := agp48Geminal_props.2
  rw [sum_pairAmp_inner φ φ hφ,
      sum_pairAmp_inner φ agp48Geminal hφ,
      sum_pairAmp_inner agp48Geminal φ hv2]
  have hconj : fockInner φ agp48Geminal = starRingEnd ℂ (fockInner agp48Geminal φ) := by
    unfold fockInner
    rw [map_sum]
    refine Finset.sum_congr rfl fun S _ => by
      rw [map_mul, RingHomCompTriple.comp_apply]; simp [mul_comm]
  rw [hconj]
  ring

private theorem wedge2_props (u₁ u₂ : Fin 8 → ℂ) (horth : IsOrthonormalPair u₁ u₂) :
    IsNParticle 8 2 (wedge2 u₁ u₂) ∧
    IsUnitState (wedge2 u₁ u₂) ∧
    ‖fockInner agp48Geminal (wedge2 u₁ u₂)‖ ^ 2 ≤ (1 / 4 : ℝ) := by
  have hval : ∀ S : Finset (Fin 8),
      wedge2 u₁ u₂ S =
        if S.card = 2 then
          ∑ i : Fin 8, ∑ j : Fin 8,
            if i < j ∧ S = {i, j} then u₁ i * u₂ j - u₁ j * u₂ i else 0
        else 0 := by
    intro S
    unfold wedge2
    simp_rw [creat_creat_vac]
    by_cases hcard : S.card = 2
    · simp only [hcard, ↓reduceIte]
      have hsplit : ∀ i j : Fin 8,
          (u₁ i * u₂ j) * (if i < j ∧ S = {i, j} then (1 : ℂ) else if j < i ∧ S = {i, j} then -1 else 0) =
          (if i < j ∧ S = {i, j} then u₁ i * u₂ j else 0) -
          (if j < i ∧ S = {i, j} then u₁ i * u₂ j else 0) := by
        intro i j
        rcases lt_trichotomy i j with hij | rfl | hji
        · by_cases hS : S = {i, j} <;> simp [hij, hij.not_gt, hS]
        · simp
        · by_cases hS : S = {i, j} <;> simp [hji, hji.not_gt, hS]
      simp_rw [hsplit, Finset.sum_sub_distrib]
      have hswap : (∑ i : Fin 8, ∑ j : Fin 8, if j < i ∧ S = {i, j} then u₁ i * u₂ j else 0) =
          ∑ i : Fin 8, ∑ j : Fin 8, if i < j ∧ S = {i, j} then u₁ j * u₂ i else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.pair_comm]
      rw [hswap, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    · simp only [hcard, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hne : ∀ a b : Fin 8, a < b → S ≠ {a, b} := by
        intro a b hab hS; exact hcard (hS ▸ Finset.card_pair hab.ne)
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hne i j hij]
      · simp
      · simp [hji, hji.not_gt, Finset.pair_comm, hne j i hji]
  have hnpart : IsNParticle 8 2 (wedge2 u₁ u₂) := by
    intro S hcard; rw [hval S]; simp [hcard]
  have hpair_eval : ∀ a b : Fin 8, a < b → wedge2 u₁ u₂ {a, b} = u₁ a * u₂ b - u₁ b * u₂ a := by
    intro a b hab
    rw [hval {a, b}]
    simp only [Finset.card_pair hab.ne, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [hab]
      · intro j _ hjb
        have hne : ¬(a < j ∧ ({a, b} : Finset (Fin 8)) = {a, j}) := by
          rintro ⟨haj, heq⟩
          have hj : j ∈ ({a, b} : Finset (Fin 8)) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact lt_irrefl _ haj
          · exact hjb rfl
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : ¬(i < j ∧ ({a, b} : Finset (Fin 8)) = {i, j}) := by
        rintro ⟨hij, heq⟩
        have hi : i ∈ ({a, b} : Finset (Fin 8)) := heq ▸ Finset.mem_insert_self i _
        have hj : j ∈ ({a, b} : Finset (Fin 8)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl
        · exact hia rfl
        · rcases hj with rfl | rfl
          · exact lt_asymm hab hij
          · exact lt_irrefl _ hij
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hconj_normSq : ∀ z : ℂ, starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hunit : IsUnitState (wedge2 u₁ u₂) := by
    unfold IsUnitState fockNormSq
    have h2 : (∑ S : Finset (Fin 8), ‖wedge2 u₁ u₂ S‖ ^ 2) =
        (1 / 2 : ℝ) * ∑ i : Fin 8, ∑ j : Fin 8, ‖u₁ i * u₂ j - u₁ j * u₂ i‖ ^ 2 := by
      have hA : (∑ p : Fin 8 × Fin 8, starRingEnd ℂ (pairAmp (wedge2 u₁ u₂) p) * pairAmp (wedge2 u₁ u₂) p).re =
          2 * ∑ S : Finset (Fin 8), ‖wedge2 u₁ u₂ S‖ ^ 2 := by
        rw [sum_pairAmp_inner (wedge2 u₁ u₂) (wedge2 u₁ u₂) hnpart]
        unfold fockInner
        simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
        congr 1
        rw [re_finset_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [hconj_normSq, Complex.ofReal_re]
      have hB : (∑ p : Fin 8 × Fin 8, starRingEnd ℂ (pairAmp (wedge2 u₁ u₂) p) * pairAmp (wedge2 u₁ u₂) p).re =
          ∑ i : Fin 8, ∑ j : Fin 8, ‖u₁ i * u₂ j - u₁ j * u₂ i‖ ^ 2 := by
        rw [re_finset_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hconj_normSq, Complex.ofReal_re, pairAmp_eq]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, hpair_eval i j hij]
        · simp
        · simp only [hji, hji.not_gt, ↓reduceIte, norm_neg]
          rw [Finset.pair_comm, hpair_eval j i hji]
          have : u₁ j * u₂ i - u₁ i * u₂ j = -(u₁ i * u₂ j - u₁ j * u₂ i) := by ring
          rw [this, norm_neg]
      linarith
    rw [h2]
    have hexpand : ∀ i j : Fin 8,
        ‖u₁ i * u₂ j - u₁ j * u₂ i‖ ^ 2 =
        ‖u₁ i‖ ^ 2 * ‖u₂ j‖ ^ 2 + ‖u₁ j‖ ^ 2 * ‖u₂ i‖ ^ 2 -
          2 * ((starRingEnd ℂ (u₁ i) * u₂ i) * (starRingEnd ℂ (u₂ j) * u₁ j)).re := by
      intro i j
      have hsq : ‖u₁ i * u₂ j - u₁ j * u₂ i‖ ^ 2 =
          (starRingEnd ℂ (u₁ i * u₂ j - u₁ j * u₂ i) * (u₁ i * u₂ j - u₁ j * u₂ i)).re := by
        rw [hconj_normSq, Complex.ofReal_re]
      rw [hsq]
      have h1 : starRingEnd ℂ (u₁ i * u₂ j - u₁ j * u₂ i) * (u₁ i * u₂ j - u₁ j * u₂ i) =
          (starRingEnd ℂ (u₁ i) * u₁ i) * (starRingEnd ℂ (u₂ j) * u₂ j) +
          (starRingEnd ℂ (u₁ j) * u₁ j) * (starRingEnd ℂ (u₂ i) * u₂ i) -
          ((starRingEnd ℂ (u₁ i) * u₂ i) * (starRingEnd ℂ (u₂ j) * u₁ j) +
           starRingEnd ℂ ((starRingEnd ℂ (u₁ i) * u₂ i) * (starRingEnd ℂ (u₂ j) * u₁ j))) := by
        simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      rw [h1, hconj_normSq (u₁ i), hconj_normSq (u₂ j), hconj_normSq (u₁ j), hconj_normSq (u₂ i)]
      simp only [Complex.sub_re, Complex.add_re, Complex.conj_re]
      have hrm : ∀ a b : ℝ, (((a : ℂ) * (b : ℂ)).re) = a * b := fun a b => by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hrm, hrm]
      ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin 8, ∑ j : Fin 8, ‖u₁ i‖ ^ 2 * ‖u₂ j‖ ^ 2) = 1 := by
      simp_rw [← Finset.mul_sum, horth.2.1, mul_one, horth.1]
    have hs2 : (∑ i : Fin 8, ∑ j : Fin 8, ‖u₁ j‖ ^ 2 * ‖u₂ i‖ ^ 2) = 1 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, horth.2.1, mul_one, horth.1]
    have hs3 : (∑ i : Fin 8, ∑ j : Fin 8,
        2 * ((starRingEnd ℂ (u₁ i) * u₂ i) * (starRingEnd ℂ (u₂ j) * u₁ j)).re) = 0 := by
      have hpull : (∑ i : Fin 8, ∑ j : Fin 8,
          2 * ((starRingEnd ℂ (u₁ i) * u₂ i) * (starRingEnd ℂ (u₂ j) * u₁ j)).re) =
          2 * ∑ i : Fin 8, ∑ j : Fin 8,
            ((starRingEnd ℂ (u₁ i) * u₂ i) * (starRingEnd ℂ (u₂ j) * u₁ j)).re := by
        symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
      rw [hpull]
      have hre : (∑ i : Fin 8, ∑ j : Fin 8,
          ((starRingEnd ℂ (u₁ i) * u₂ i) * (starRingEnd ℂ (u₂ j) * u₁ j)).re) =
          ((∑ i : Fin 8, starRingEnd ℂ (u₁ i) * u₂ i) *
            (∑ j : Fin 8, starRingEnd ℂ (u₂ j) * u₁ j)).re := by
        rw [Finset.sum_mul, re_finset_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, re_finset_sum]
      rw [hre, horth.2.2, zero_mul, Complex.zero_re, mul_zero]
    rw [hs1, hs2, hs3]
    norm_num
  have hinner_le : ‖fockInner agp48Geminal (wedge2 u₁ u₂)‖ ^ 2 ≤ (1 / 4 : ℝ) := by
    have hform : fockInner agp48Geminal (wedge2 u₁ u₂) =
        (1 / 2 : ℂ) * ∑ r : Fin 4,
          (u₁ ⟨2 * r.val, by omega⟩ * u₂ ⟨2 * r.val + 1, by omega⟩ -
           u₁ ⟨2 * r.val + 1, by omega⟩ * u₂ ⟨2 * r.val, by omega⟩) := by
      unfold fockInner agp48Geminal
      have hflt : Finset.univ.filter (fun S : Finset (Fin 8) => ∃ r : Fin 4, S = agpPair r) =
          Finset.univ.image agpPair := by ext S; simp [eq_comm]
      have h1 : (∑ S : Finset (Fin 8),
          starRingEnd ℂ (if ∃ r : Fin 4, S = agpPair r then (1 / 2 : ℂ) else 0) *
            wedge2 u₁ u₂ S) =
          ∑ S ∈ Finset.univ.image agpPair, (1 / 2 : ℂ) * wedge2 u₁ u₂ S := by
        rw [← hflt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        split_ifs
        · simp only [map_div₀, map_one, map_ofNat]
        · simp
      rw [h1, Finset.sum_image (fun r _ s _ h => agpPair_injective h), ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      exact hpair_eval ⟨2 * r.val, by omega⟩ ⟨2 * r.val + 1, by omega⟩ (by show 2 * r.val < 2 * r.val + 1; omega)
    rw [hform, norm_mul, mul_pow]
    have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num
    rw [hhalf]
    have hsum_le : ‖∑ r : Fin 4,
        (u₁ ⟨2 * r.val, by omega⟩ * u₂ ⟨2 * r.val + 1, by omega⟩ -
         u₁ ⟨2 * r.val + 1, by omega⟩ * u₂ ⟨2 * r.val, by omega⟩)‖ ≤ 1 := by
      have htri : ‖∑ r : Fin 4,
          (u₁ ⟨2 * r.val, by omega⟩ * u₂ ⟨2 * r.val + 1, by omega⟩ -
           u₁ ⟨2 * r.val + 1, by omega⟩ * u₂ ⟨2 * r.val, by omega⟩)‖ ≤
          ∑ r : Fin 4,
            (‖u₁ ⟨2 * r.val, by omega⟩‖ * ‖u₂ ⟨2 * r.val + 1, by omega⟩‖ +
             ‖u₁ ⟨2 * r.val + 1, by omega⟩‖ * ‖u₂ ⟨2 * r.val, by omega⟩‖) := by
        calc
          ‖∑ r : Fin 4, _‖
              ≤ ∑ r : Fin 4, ‖u₁ ⟨2 * r.val, by omega⟩ * u₂ ⟨2 * r.val + 1, by omega⟩ -
                  u₁ ⟨2 * r.val + 1, by omega⟩ * u₂ ⟨2 * r.val, by omega⟩‖ := norm_sum_le _ _
          _ ≤ ∑ r : Fin 4, (‖u₁ ⟨2 * r.val, by omega⟩‖ * ‖u₂ ⟨2 * r.val + 1, by omega⟩‖ +
                ‖u₁ ⟨2 * r.val + 1, by omega⟩‖ * ‖u₂ ⟨2 * r.val, by omega⟩‖) := by
                refine Finset.sum_le_sum fun r _ => ?_
                have := norm_sub_le (u₁ ⟨2 * r.val, by omega⟩ * u₂ ⟨2 * r.val + 1, by omega⟩)
                  (u₁ ⟨2 * r.val + 1, by omega⟩ * u₂ ⟨2 * r.val, by omega⟩)
                simpa only [norm_mul] using this
      have hamgm : (∑ r : Fin 4,
          (‖u₁ ⟨2 * r.val, by omega⟩‖ * ‖u₂ ⟨2 * r.val + 1, by omega⟩‖ +
           ‖u₁ ⟨2 * r.val + 1, by omega⟩‖ * ‖u₂ ⟨2 * r.val, by omega⟩‖)) ≤ 1 := by
        have hpt : ∀ r : Fin 4,
            ‖u₁ ⟨2 * r.val, by omega⟩‖ * ‖u₂ ⟨2 * r.val + 1, by omega⟩‖ +
            ‖u₁ ⟨2 * r.val + 1, by omega⟩‖ * ‖u₂ ⟨2 * r.val, by omega⟩‖ ≤
            (‖u₁ ⟨2 * r.val, by omega⟩‖ ^ 2 + ‖u₁ ⟨2 * r.val + 1, by omega⟩‖ ^ 2 +
             ‖u₂ ⟨2 * r.val, by omega⟩‖ ^ 2 + ‖u₂ ⟨2 * r.val + 1, by omega⟩‖ ^ 2) / 2 := by
          intro r
          nlinarith [sq_nonneg (‖u₁ ⟨2 * r.val, by omega⟩‖ - ‖u₂ ⟨2 * r.val + 1, by omega⟩‖),
                     sq_nonneg (‖u₁ ⟨2 * r.val + 1, by omega⟩‖ - ‖u₂ ⟨2 * r.val, by omega⟩‖)]
        have hfin8 : ∀ f : Fin 8 → ℝ,
            (∑ r : Fin 4, (f ⟨2 * r.val, by omega⟩ + f ⟨2 * r.val + 1, by omega⟩)) =
            ∑ i : Fin 8, f i := by
          intro f
          rw [Fin.sum_univ_four, Fin.sum_univ_eight]
          change (f 0 + f 1) + (f 2 + f 3) + (f 4 + f 5) + (f 6 + f 7) =
            f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
          ring
        have htot : (∑ r : Fin 4,
            (‖u₁ ⟨2 * r.val, by omega⟩‖ ^ 2 + ‖u₁ ⟨2 * r.val + 1, by omega⟩‖ ^ 2 +
             ‖u₂ ⟨2 * r.val, by omega⟩‖ ^ 2 + ‖u₂ ⟨2 * r.val + 1, by omega⟩‖ ^ 2) / 2) = 1 := by
          have h1 : ∀ r : Fin 4,
              (‖u₁ ⟨2 * r.val, by omega⟩‖ ^ 2 + ‖u₁ ⟨2 * r.val + 1, by omega⟩‖ ^ 2 +
               ‖u₂ ⟨2 * r.val, by omega⟩‖ ^ 2 + ‖u₂ ⟨2 * r.val + 1, by omega⟩‖ ^ 2) / 2 =
              (1 / 2 : ℝ) * (‖u₁ ⟨2 * r.val, by omega⟩‖ ^ 2 + ‖u₁ ⟨2 * r.val + 1, by omega⟩‖ ^ 2) +
              (1 / 2 : ℝ) * (‖u₂ ⟨2 * r.val, by omega⟩‖ ^ 2 + ‖u₂ ⟨2 * r.val + 1, by omega⟩‖ ^ 2) :=
            fun r => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hfin8 (fun i => ‖u₁ i‖ ^ 2), hfin8 (fun i => ‖u₂ i‖ ^ 2), horth.1, horth.2.1]
          norm_num
        linarith [Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r]
      linarith
    have hsq_le : ‖∑ r : Fin 4,
        (u₁ ⟨2 * r.val, by omega⟩ * u₂ ⟨2 * r.val + 1, by omega⟩ -
         u₁ ⟨2 * r.val + 1, by omega⟩ * u₂ ⟨2 * r.val, by omega⟩)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (∑ r : Fin 4,
        (u₁ ⟨2 * r.val, by omega⟩ * u₂ ⟨2 * r.val + 1, by omega⟩ -
         u₁ ⟨2 * r.val + 1, by omega⟩ * u₂ ⟨2 * r.val, by omega⟩))]
    nlinarith
  exact ⟨hnpart, hunit, hinner_le⟩

theorem c01_fock_car_slater_and_majtey_obstruction :
    (∀ (d : ℕ) (i j : Fin d) (ψ : Fock d) (S : Finset (Fin d)),
      annih i (annih j ψ) S + annih j (annih i ψ) S = 0 ∧
      creat i (creat j ψ) S + creat j (creat i ψ) S = 0 ∧
      annih i (creat j ψ) S + creat j (annih i ψ) S = (if i = j then ψ S else 0)) ∧
    (∀ (d : ℕ) (i : Fin d) (ψ φ : Fock d),
      fockInner (annih i ψ) φ = fockInner ψ (creat i φ)) ∧
    (∀ (d : ℕ) (S : Finset (Fin d)),
      IsUnitState (slaterState S) ∧
      IsNParticle d S.card (slaterState S) ∧
      (∀ i : Fin d, occ (slaterState S) i = if i ∈ S then 1 else 0) ∧
      P1 (slaterState S) = (S.card : ℝ) ∧
      Delta1 S.card (slaterState S) = 0 ∧
      P2 (slaterState S) = (Nat.choose S.card 2 : ℝ) ∧
      D2 S.card (slaterState S) = 0 ∧
      Lcum (slaterState S) = 0) ∧
    (IsUnitState agp48State ∧ IsNParticle 8 4 agp48State ∧
     IsUnitState agp48Geminal ∧ IsNParticle 8 2 agp48Geminal ∧
     (∀ φ : Fock 8, IsNParticle 8 2 φ →
       rho2Quad 4 agp48State φ =
         (1 / 36 : ℂ) * fockInner φ φ +
         (2 / 9 : ℂ) * (starRingEnd ℂ (fockInner agp48Geminal φ) * fockInner agp48Geminal φ)) ∧
     rho2Quad 4 agp48State agp48Geminal = (1 / 4 : ℂ) ∧
     (∀ u₁ u₂ : Fin 8 → ℂ, IsOrthonormalPair u₁ u₂ →
       IsNParticle 8 2 (wedge2 u₁ u₂) ∧
       IsUnitState (wedge2 u₁ u₂) ∧
       ‖fockInner agp48Geminal (wedge2 u₁ u₂)‖ ^ 2 ≤ (1 / 4 : ℝ) ∧
       (rho2Quad 4 agp48State (wedge2 u₁ u₂)).re ≤ (1 / 12 : ℝ) ∧
       (rho2Quad 4 agp48State (wedge2 u₁ u₂)).re < (1 / 4 : ℝ) ∧
       (∀ c : ℂ, ‖c‖ = 1 → wedge2 u₁ u₂ ≠ fun S => c * agp48Geminal S))) ∧
    (∀ (d : ℕ) (ψ : Fock d) (i j : Fin d),
      IsUnitState ψ → i < j →
      (rho2Quad 4 ψ (creat i (creat j (vacuum d)))).re ≤ (1 / 6 : ℝ)) := by
  have hinner_self : ∀ {d : ℕ} (φ : Fock d), fockInner φ φ = ((fockNormSq φ : ℝ) : ℂ) := by
    intro d φ
    unfold fockInner fockNormSq
    push_cast
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d i j ψ S
    exact ⟨car_annih_annih i j ψ S, car_creat_creat i j ψ S, car_annih_creat i j ψ S⟩
  · intro d i ψ φ
    exact annih_adjoint_creat i ψ φ
  · intro d S
    exact slater_invariants S
  · have hS := agp48State_props
    have hV := agp48Geminal_props
    have hv_inner : fockInner agp48Geminal agp48Geminal = 1 := by
      rw [hinner_self, hV.1, Complex.ofReal_one]
    have hv_eig : rho2Quad 4 agp48State agp48Geminal = (1 / 4 : ℂ) := by
      rw [rho2Quad_agp48State agp48Geminal hV.2, hv_inner]
      norm_num
    refine ⟨hS.1, hS.2, hV.1, hV.2, rho2Quad_agp48State, hv_eig, ?_⟩
    intro u₁ u₂ horth
    rcases wedge2_props u₁ u₂ horth with ⟨hnw, huw, hle⟩
    have hw_inner : fockInner (wedge2 u₁ u₂) (wedge2 u₁ u₂) = 1 := by
      rw [hinner_self, huw, Complex.ofReal_one]
    have hquad_re : (rho2Quad 4 agp48State (wedge2 u₁ u₂)).re =
        1 / 36 + (2 / 9 : ℝ) * ‖fockInner agp48Geminal (wedge2 u₁ u₂)‖ ^ 2 := by
      rw [rho2Quad_agp48State (wedge2 u₁ u₂) hnw, hw_inner, mul_one]
      have hconj : starRingEnd ℂ (fockInner agp48Geminal (wedge2 u₁ u₂)) *
          fockInner agp48Geminal (wedge2 u₁ u₂) =
          ((‖fockInner agp48Geminal (wedge2 u₁ u₂)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hconj]
      have hcast : (1 / 36 : ℂ) + (2 / 9 : ℂ) * ((‖fockInner agp48Geminal (wedge2 u₁ u₂)‖ ^ 2 : ℝ) : ℂ) =
          (((1 / 36 : ℝ) + (2 / 9 : ℝ) * ‖fockInner agp48Geminal (wedge2 u₁ u₂)‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
    have hle12 : (rho2Quad 4 agp48State (wedge2 u₁ u₂)).re ≤ (1 / 12 : ℝ) := by linarith
    have hlt4 : (rho2Quad 4 agp48State (wedge2 u₁ u₂)).re < (1 / 4 : ℝ) := by linarith
    refine ⟨hnw, huw, hle, hle12, hlt4, ?_⟩
    intro c hc heq
    have hnorm1 : ‖fockInner agp48Geminal (wedge2 u₁ u₂)‖ ^ 2 = 1 := by
      rw [heq]
      have hlin : fockInner agp48Geminal (fun S => c * agp48Geminal S) =
          c * fockInner agp48Geminal agp48Geminal := by
        unfold fockInner
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
      rw [hlin, hv_inner, mul_one, hc, one_pow]
    linarith
  · intro d ψ i j hunit hij
    unfold rho2Quad gamma2Quad
    have hc42 : (Nat.choose 4 2 : ℂ) = 6 := by
      exact_mod_cast (by decide : Nat.choose 4 2 = 6)
    rw [hc42]
    have hamp : ∀ p : Fin d × Fin d,
        pairAmp (creat i (creat j (vacuum d))) p =
          if p = (i, j) then 1 else if p = (j, i) then -1 else 0 := by
      intro ⟨a, b⟩
      rw [pairAmp_eq, creat_creat_vac]
      rcases lt_trichotomy a b with hab | rfl | hba
      · by_cases h1 : (a, b) = (i, j)
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp [hij]
        · have h2 : (a, b) ≠ (j, i) := by
            intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hij hab
          have hset : ({a, b} : Finset (Fin d)) ≠ {i, j} := by
            intro heq
            have ha : a ∈ ({i, j} : Finset (Fin d)) := heq ▸ Finset.mem_insert_self a _
            have hb : b ∈ ({i, j} : Finset (Fin d)) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact lt_irrefl _ hab
            · exact h1 rfl
            · exact lt_asymm hij hab
            · exact lt_irrefl _ hab
          simp [hab, h1, h2, hset]
      · have h1 : (a, a) ≠ (i, j) := by
          intro h; rcases Prod.mk.inj h with ⟨rfl, h2⟩; exact hij.ne h2
        have h2 : (a, a) ≠ (j, i) := by
          intro h; rcases Prod.mk.inj h with ⟨rfl, h3⟩; exact hij.ne' h3
        simp [h1, h2]
      · by_cases h2 : (a, b) = (j, i)
        · rcases Prod.mk.inj h2 with ⟨ha, hb⟩
          subst a; subst b
          have h1 : (j, i) ≠ (i, j) := fun h => hij.ne' (Prod.mk.inj h).1
          simp [hij, hij.not_gt, h1, Finset.pair_comm]
        · have h1 : (a, b) ≠ (i, j) := by
            intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_asymm hij hba
          have hset : ({a, b} : Finset (Fin d)) ≠ {i, j} := by
            intro heq
            have ha : a ∈ ({i, j} : Finset (Fin d)) := heq ▸ Finset.mem_insert_self a _
            have hb : b ∈ ({i, j} : Finset (Fin d)) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact lt_irrefl _ hba
            · exact lt_asymm hij hba
            · exact h2 rfl
            · exact lt_irrefl _ hba
          simp [hba, hba.not_gt, h1, h2, hset]
    simp_rw [hamp]
    have hne : (i, j) ≠ (j, i) := fun h => hij.ne (Prod.mk.inj h).1
    have hsum : (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
        starRingEnd ℂ (if p = (i, j) then (1 : ℂ) else if p = (j, i) then -1 else 0) *
          Hmat ψ q p *
          (if q = (i, j) then 1 else if q = (j, i) then -1 else 0)) =
        4 * Hmat ψ (i, j) (i, j) := by
      have hpair_sum : ∀ f : Fin d × Fin d → ℂ,
          (∑ p : Fin d × Fin d,
            (if p = (i, j) then (1 : ℂ) else if p = (j, i) then -1 else 0) * f p) =
          f (i, j) - f (j, i) := by
        intro f
        have h1 : ∀ p : Fin d × Fin d,
            (if p = (i, j) then (1 : ℂ) else if p = (j, i) then -1 else 0) * f p =
            (if p = (i, j) then f p else 0) - (if p = (j, i) then f p else 0) := by
          intro p
          by_cases h1 : p = (i, j)
          · subst h1; simp [hne]
          · by_cases h2 : p = (j, i)
            · subst h2; simp [hne.symm]
            · simp [h1, h2]
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp
      have hconj_ite : ∀ p : Fin d × Fin d,
          starRingEnd ℂ (if p = (i, j) then (1 : ℂ) else if p = (j, i) then -1 else 0) =
          if p = (i, j) then 1 else if p = (j, i) then -1 else 0 := by
        intro p; split_ifs <;> simp
      simp_rw [hconj_ite]
      have hinner : ∀ p : Fin d × Fin d,
          (∑ q : Fin d × Fin d,
            (if p = (i, j) then (1 : ℂ) else if p = (j, i) then -1 else 0) * Hmat ψ q p *
              (if q = (i, j) then 1 else if q = (j, i) then -1 else 0)) =
          (if p = (i, j) then (1 : ℂ) else if p = (j, i) then -1 else 0) *
            (Hmat ψ (i, j) p - Hmat ψ (j, i) p) := by
        intro p
        have hrew : ∀ q : Fin d × Fin d,
            (if p = (i, j) then (1 : ℂ) else if p = (j, i) then -1 else 0) * Hmat ψ q p *
              (if q = (i, j) then 1 else if q = (j, i) then -1 else 0) =
            (if p = (i, j) then (1 : ℂ) else if p = (j, i) then -1 else 0) *
              ((if q = (i, j) then 1 else if q = (j, i) then -1 else 0) * Hmat ψ q p) :=
          fun q => by ring
        simp_rw [hrew, ← Finset.mul_sum, hpair_sum]
      simp_rw [hinner, hpair_sum]
      have hswapL : ∀ r : Fin d × Fin d, Hmat ψ (j, i) r = -Hmat ψ (i, j) r := by
        intro ⟨m, n⟩; unfold Hmat fockInner; dsimp only
        have hfun : ∀ S, annih i (annih j ψ) S = -annih j (annih i ψ) S := fun S => by
          have := car_annih_annih i j ψ S; linear_combination this
        simp_rw [hfun, map_neg, neg_mul, Finset.sum_neg_distrib]
      have hswapR : ∀ r : Fin d × Fin d, Hmat ψ r (j, i) = -Hmat ψ r (i, j) := by
        intro ⟨k, l⟩; unfold Hmat fockInner; dsimp only
        have hfun : ∀ S, annih i (annih j ψ) S = -annih j (annih i ψ) S := fun S => by
          have := car_annih_annih i j ψ S; linear_combination this
        simp_rw [hfun, mul_neg, Finset.sum_neg_distrib]
      rw [hswapL (i, j), hswapR (i, j), hswapL (j, i), hswapR (i, j)]
      ring
    rw [hsum]
    have hdiag : Hmat ψ (i, j) (i, j) = ((pij ψ i j : ℝ) : ℂ) := hinner_self _
    rw [hdiag]
    have hre : ((1 / 4 : ℂ) * (4 * ((pij ψ i j : ℝ) : ℂ)) / 6).re = pij ψ i j / 6 := by
      have : (1 / 4 : ℂ) * (4 * ((pij ψ i j : ℝ) : ℂ)) / 6 = ((pij ψ i j / 6 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
    have hpij_le : pij ψ i j ≤ 1 := by
      unfold pij
      calc
        fockNormSq (annih j (annih i ψ)) ≤ fockNormSq (annih i ψ) := fockNormSq_annih_le j _
        _ ≤ fockNormSq ψ := fockNormSq_annih_le i ψ
        _ = 1 := hunit
    linarith

end FermionicCLR
