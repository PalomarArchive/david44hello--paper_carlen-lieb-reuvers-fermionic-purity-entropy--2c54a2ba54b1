/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
import FermionicCLR.LaneA.Sec2FockMajtey
import FermionicCLR.LaneA.Sec4HodgeDual
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Particle–hole duality across all fermionic cuts

The comparison extends Theorem 1.3(2) to a polynomial of overlaps for two
possibly different pure states in arbitrary occupation coordinates. It also
gives exact purity deficits for every proper cut with at most three holes.
The scope is finite orbital dimension. The general purity and entropy
conjectures are outside this comparison.
-/

@[expose] public section
noncomputable section

namespace FermionCuts

open Polynomial
open scoped BigOperators

abbrev Config (d : ℕ) := Finset (Fin d)
abbrev State (d : ℕ) := Config d → ℂ

/-- A normalized pure state in the N-particle exterior sector. -/
def sector {d : ℕ} (N : ℕ) (ψ : State d) : Prop :=
  (∀ I, I.card ≠ N → ψ I = 0) ∧ ∑ I, ‖ψ I‖ ^ 2 = 1

/-- Antiunitary particle–hole transformation in occupation coordinates. -/
def hole {d : ℕ} (ψ : State d) : State d :=
  fun I => starRingEnd ℂ (ψ Iᶜ) * (-1 : ℂ) ^ (∑ i ∈ I, i.val)

/-- Sign of moving the ordered list I ahead of the ordered spectator list R
when the two lists are disjoint. -/
def shuffle {d : ℕ} (I R : Config d) : ℂ :=
  ∏ i ∈ I, (-1 : ℂ) ^ (R.filter (· < i)).card

def amplitude {d : ℕ} (ψ : State d) (I R : Config d) : ℂ :=
  if Disjoint I R then shuffle I R * ψ (I ∪ R) else 0

/-- Exterior-basis reduced matrix. At fixed particle number the entry is
zero unless I and J have the same cardinality. There is no trace rescaling. -/
def marginal {d : ℕ} (ψ : State d) (I J : Config d) : ℂ :=
  ∑ R, amplitude ψ I R * starRingEnd ℂ (amplitude ψ J R)

/-- The coefficient of X^k is the real Hilbert–Schmidt overlap of the two
k-particle reduced matrices. On the diagonal this is the purity P_k. -/
def overlaps {d : ℕ} (ψ φ : State d) : ℝ[X] :=
  ∑ I, ∑ J, C (marginal ψ I J * marginal φ J I).re * X ^ I.card

def deficit {d : ℕ} (N : ℕ) (ψ : State d) (k : ℕ) : ℝ :=
  (N.choose k : ℝ) - (overlaps ψ ψ).coeff k

end FermionCuts
end
end

noncomputable section
namespace FermionCuts
open Polynomial Finset
open scoped BigOperators ComplexOrder Matrix
variable {d N M : ℕ} {ψ φ : State d} {I J R S U V K : Config d}

private lemma sh_left (h : Disjoint I J) : shuffle (I ∪ J) R = shuffle I R * shuffle J R :=
  prod_union h

private lemma sh_right (h : Disjoint R S) : shuffle I (R ∪ S) = shuffle I R * shuffle I S := by
  unfold shuffle
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    rw [filter_union, card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _)), pow_add]

private lemma sh_sq (I R : Config d) : shuffle I R ^ 2 = 1 := by
  unfold shuffle
  rw [← prod_pow]
  refine prod_eq_one fun i _ => ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

@[simp] private lemma sh_real (I R : Config d) :
    starRingEnd ℂ (shuffle I R) = shuffle I R := by simp [shuffle]

private lemma sh_swap (h : Disjoint I R) :
    shuffle I R * shuffle R I = (-1 : ℂ) ^ (I.card * R.card) := by
  have alt (A B : Config d) :
      shuffle A B = ∏ i ∈ A, ∏ j ∈ B, if j < i then (-1 : ℂ) else 1 := by
    simp [shuffle, ← prod_filter]
  rw [alt, alt, prod_comm (s := R) (t := I), ← prod_mul_distrib]
  calc
    _ = ∏ _i ∈ I, ∏ _j ∈ R, (-1 : ℂ) := by
      refine prod_congr rfl fun i hi => ?_
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j hj => ?_
      have hn : i ≠ j := fun e => disjoint_left.mp h hi (e.symm ▸ hj)
      rcases lt_or_gt_of_ne hn with a | a <;> simp [a, a.not_gt]
    _ = _ := by simp [← pow_mul, Nat.mul_comm]

private def weight (ψ φ : State d) (I J R S : Config d) : ℝ :=
  (amplitude ψ I R * starRingEnd ℂ (amplitude ψ J R) *
    (amplitude φ J S * starRingEnd ℂ (amplitude φ I S))).re

private lemma weight_open (ψ φ : State d) (h : Disjoint (I ∪ J) (R ∪ S)) :
    weight ψ φ I J R S =
    (shuffle I R * shuffle J R * shuffle I S * shuffle J S *
      (ψ (I ∪ R) * starRingEnd ℂ (ψ (J ∪ R)) *
        (φ (J ∪ S) * starRingEnd ℂ (φ (I ∪ S))))).re := by
  simp only [disjoint_union_left, disjoint_union_right] at h
  simp only [weight, amplitude, h.1.1, h.1.2, h.2.1, h.2.2, ite_true, map_mul, sh_real]
  congr 1
  ring

private lemma weight_zero (ψ φ : State d) (h : ¬ Disjoint (I ∪ J) (R ∪ S)) :
    weight ψ φ I J R S = 0 := by
  simp only [disjoint_union_left, disjoint_union_right] at h
  rcases not_and_or.mp h with h | h <;> rcases not_and_or.mp h with h | h <;>
    simp [weight, amplitude, h]

private lemma weight_cards (hp : sector N ψ) (hq : sector M φ) (hw : weight ψ φ I J R S ≠ 0) :
    I.card + R.card = N ∧ J.card + R.card = N ∧
      I.card + S.card = M ∧ J.card + S.card = M := by
  have nz {n : ℕ} {x : State d} (hx : sector n x) (A B : Config d)
      (hne : amplitude x A B ≠ 0) : A.card + B.card = n := by
    by_contra he
    by_cases hd : Disjoint A B
    · exact hne (by simp [amplitude, hd, hx.1 _ (by rw [card_union_of_disjoint hd]; exact he)])
    · exact hne (by simp [amplitude, hd])
  exact ⟨nz hp I R (fun h => hw (by simp [weight,h])),
    nz hp J R (fun h => hw (by simp [weight,h])),
    nz hq I S (fun h => hw (by simp [weight,h])),
    nz hq J S (fun h => hw (by simp [weight,h]))⟩

private abbrev Frame (d : ℕ) := Config d × Config d × Config d × Config d

private def legal : Finset (Frame d) :=
  univ.filter fun p => Disjoint (p.1 ∪ p.2.1) (p.2.2.1 ∪ p.2.2.2)

private def reduced : Finset (Frame d) :=
  legal.filter fun p => Disjoint p.1 p.2.1

private def wt (ψ φ : State d) (p : Frame d) := weight ψ φ p.1 p.2.1 p.2.2.1 p.2.2.2

private lemma expand (ψ φ : State d) :
    overlaps ψ φ = ∑ p ∈ legal, C (wt ψ φ p) * X ^ p.1.card := by
  have he : (∑ p ∈ legal, C (wt ψ φ p) * X ^ p.1.card) =
      ∑ p : Frame d, C (wt ψ φ p) * X ^ p.1.card := by
    refine sum_subset (subset_univ _) ?_
    rintro ⟨I,J,R,S⟩ _ hn
    simp only [legal, mem_filter, mem_univ, true_and] at hn
    simp [wt, weight_zero ψ φ hn]
  rw [he]
  simp only [overlaps, marginal, Fintype.sum_prod_type, sum_mul, mul_sum, Complex.re_sum,
    map_sum, wt, weight]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]

/-- Moving K from both spectators into the cuts leaves the four signs unchanged. -/
private lemma move (ψ φ : State d) (h : Disjoint (I ∪ J) (R ∪ S)) (hk : K ⊆ R ∩ S) :
    weight ψ φ (I ∪ K) (J ∪ K) (R \ K) (S \ K) = weight ψ φ I J R S := by
  have ha : K ⊆ R := hk.trans inter_subset_left
  have hb : K ⊆ S := hk.trans inter_subset_right
  have h' : Disjoint ((I ∪ K) ∪ (J ∪ K)) ((R \ K) ∪ (S \ K)) := by
    simp only [disjoint_left, mem_union, mem_sdiff] at h ⊢
    grind
  have hi : Disjoint I K := h.mono subset_union_left (ha.trans subset_union_left)
  have hj : Disjoint J K := h.mono subset_union_right (ha.trans subset_union_left)
  have step (A B : Config d) (hAB : K ⊆ B) : shuffle A (B \ K) = shuffle A B * shuffle A K := by
    have hx : Disjoint (B \ K) K := sdiff_disjoint
    have hy := sh_right (I := A) hx
    rw [sdiff_union_of_subset hAB] at hy
    rw [hy, mul_assoc, ← sq, sh_sq, mul_one]
  have eq (A B : Config d) (hAB : K ⊆ B) : A ∪ K ∪ (B \ K) = A ∪ B := by
    rw [union_assoc, union_comm K, sdiff_union_of_subset hAB]
  rw [weight_open ψ φ h', weight_open ψ φ h, eq I R ha, eq J R ha, eq I S hb, eq J S hb]
  simp only [sh_left hi, sh_left hj]
  congr 2
  rw [step I R ha, step J R ha, step I S hb, step J S hb]
  ring_nf
  simp only [sh_sq, mul_one]

private def choices (p : Frame d) := (p.2.2.1 ∩ p.2.2.2).powerset
private abbrev Marked (d : ℕ) := Σ _ : Frame d, Config d

private def mark : Marked d → Frame d
  | ⟨(I,J,R,S),K⟩ => (I ∪ K, J ∪ K, R \ K, S \ K)

private def unmark : Frame d → Marked d
  | (I,J,R,S) => ⟨(I \ J, J \ I, R ∪ (I ∩ J), S ∪ (I ∩ J)), I ∩ J⟩

private lemma mark_valid (x : Marked d) (hx : x ∈ reduced.sigma choices) : mark x ∈ legal := by
  obtain ⟨⟨I,J,R,S⟩,K⟩ := x
  simp only [mem_sigma, reduced, legal, choices, mem_filter, mem_univ, true_and, mem_powerset,
    disjoint_left, mem_union, mark, mem_sdiff] at hx ⊢
  grind

private lemma unmark_valid (x : Frame d) (hx : x ∈ legal) : unmark x ∈ reduced.sigma choices := by
  obtain ⟨I,J,R,S⟩ := x
  simp only [mem_sigma, reduced, legal, choices, mem_filter, mem_univ, true_and, mem_powerset,
    disjoint_left, mem_union, unmark, mem_sdiff, subset_iff, mem_inter] at hx ⊢
  grind

private lemma unmark_mark (x : Marked d) (hx : x ∈ reduced.sigma choices) : unmark (mark x) = x := by
  obtain ⟨⟨I,J,R,S⟩,K⟩ := x
  simp only [mem_sigma, reduced, legal, choices, mem_filter, mem_univ, true_and, mem_powerset,
    disjoint_left, mem_union, subset_iff, mem_inter] at hx
  simp only [mark, unmark]
  have hki : (I ∪ K) ∩ (J ∪ K) = K := by ext; simp; grind
  rw [hki]
  have hi : (I ∪ K) \ (J ∪ K) = I := by ext; simp; grind
  have hj : (J ∪ K) \ (I ∪ K) = J := by ext; simp; grind
  rw [hi, hj, sdiff_union_of_subset (show K ⊆ R by intro i hi; exact (hx.2 hi).1),
    sdiff_union_of_subset (show K ⊆ S by intro i hi; exact (hx.2 hi).2)]

private lemma mark_unmark (x : Frame d) (hx : x ∈ legal) : mark (unmark x) = x := by
  obtain ⟨I,J,R,S⟩ := x
  simp only [legal, mem_filter, mem_univ, true_and, disjoint_left, mem_union] at hx
  simp only [mark, unmark, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp <;> grind

private def meetSize (p : Frame d) := (p.2.2.1 ∩ p.2.2.2).card

private lemma grouped (ψ φ : State d) :
    overlaps ψ φ = ∑ p ∈ reduced, C (wt ψ φ p) * X ^ p.1.card * (1 + X) ^ meetSize p := by
  have hp (p : Frame d) : (1 + X : ℝ[X]) ^ meetSize p = ∑ K ∈ choices p, X ^ K.card := by
    simpa [meetSize, choices] using
      (prod_one_add (f := fun _ => (X : ℝ[X])) (p.2.2.1 ∩ p.2.2.2))
  rw [expand]
  simp_rw [hp, mul_sum]
  rw [sum_sigma']
  symm
  refine sum_bij' (fun p _ => mark p) (fun q _ => unmark q) mark_valid unmark_valid
    unmark_mark mark_unmark ?_
  rintro ⟨⟨I,J,R,S⟩,K⟩ hx
  simp only [reduced, legal, choices, mem_sigma, mem_filter, mem_univ, true_and, mem_powerset] at hx
  have hi : Disjoint I K := hx.1.1.mono subset_union_left
    ((hx.2.trans inter_subset_left).trans subset_union_left)
  simp only [mark, wt, move ψ φ hx.1.1 hx.2, card_union_of_disjoint hi, pow_add, mul_assoc]

private def phase (U : Config d) : ℂ := (-1 : ℂ) ^ (∑ i ∈ U, i.val)

private lemma phase_union (h : Disjoint I R) : phase (I ∪ R) = phase I * phase R := by
  rw [phase, phase, phase, sum_union h, pow_add]

private lemma phase_sq (U : Config d) : phase U ^ 2 = 1 := by
  unfold phase
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

@[simp] private lemma phase_real (U : Config d) : starRingEnd ℂ (phase U) = phase U := by
  simp [phase]

private lemma h_amp (ψ : State d) (I R : Config d) :
    hole ψ (I ∪ R) = starRingEnd ℂ (ψ (I ∪ R)ᶜ) * phase (I ∪ R) := rfl

private def flip : Frame d → Frame d
  | (I,J,R,S) => (I,J,(I ∪ J ∪ R)ᶜ,(I ∪ J ∪ S)ᶜ)

private lemma flip_valid (p : Frame d) (hp : p ∈ reduced) : flip p ∈ reduced := by
  obtain ⟨I,J,R,S⟩ := p
  simp only [flip, reduced, legal, mem_filter, mem_univ, true_and, disjoint_left, mem_union,
    mem_compl] at hp ⊢
  grind

private lemma flip_twice (p : Frame d) (hp : p ∈ reduced) : flip (flip p) = p := by
  obtain ⟨I,J,R,S⟩ := p
  simp only [reduced, legal, mem_filter, mem_univ, true_and, disjoint_left, mem_union] at hp
  simp only [flip, Prod.mk.injEq, true_and]
  constructor <;> ext <;> simp <;> grind

private lemma sh_compl (U : Config d) (h : Disjoint V R) :
    shuffle U (V ∪ R)ᶜ = shuffle U Vᶜ * shuffle U R := by
  have he : (V ∪ R)ᶜ ∪ R = Vᶜ := by
    simp only [disjoint_left] at h
    ext
    simp
    grind
  have hd : Disjoint (V ∪ R)ᶜ R := by
    simp only [disjoint_left, mem_compl, mem_union]
    grind
  have ht := sh_right (I := U) hd
  rw [he] at ht
  rw [ht, mul_assoc, ← sq, sh_sq, mul_one]

private lemma flip_wt (ψ φ : State d) (p : Frame d) (hp : p ∈ reduced) :
    wt (hole ψ) (hole φ) (flip p) = wt ψ φ p := by
  have hp' := flip_valid p hp
  obtain ⟨I,J,R,S⟩ := p
  simp only [flip, reduced, legal, mem_filter, mem_univ, true_and] at hp hp'
  simp only [wt, flip, weight_open _ _ hp.1, weight_open _ _ hp'.1]
  have e1 (A : Config d) (hA : Disjoint (I ∪ J) A) :
      (I ∪ (I ∪ J ∪ A)ᶜ)ᶜ = J ∪ A ∧ (J ∪ (I ∪ J ∪ A)ᶜ)ᶜ = I ∪ A := by
    have hij := hp.2
    simp only [disjoint_left, mem_union] at hij hA
    constructor <;> ext <;> simp <;> grind
  obtain ⟨hr,hs⟩ := disjoint_union_right.mp hp.1
  obtain ⟨hr',hs'⟩ := disjoint_union_right.mp hp'.1
  obtain ⟨hir,hjr⟩ := disjoint_union_left.mp hr'
  obtain ⟨his,hjs⟩ := disjoint_union_left.mp hs'
  simp only [h_amp, (e1 R hr).1, (e1 R hr).2, (e1 S hs).1, (e1 S hs).2,
    phase_union hir, phase_union hjr, phase_union his, phase_union hjs, map_mul, phase_real,
    starRingEnd_self_apply, sh_compl _ hr, sh_compl _ hs]
  congr 1
  ring_nf
  simp only [sh_sq, phase_sq, mul_one, one_mul]

private lemma meet_flip (hp : sector N ψ) (hq : sector M φ) (p : Frame d)
    (hr : p ∈ reduced) (hw : wt ψ φ p ≠ 0) :
    N + M + meetSize (flip p) = d + meetSize p := by
  obtain ⟨I,J,R,S⟩ := p
  simp only [reduced, legal, mem_filter, mem_univ, true_and] at hr
  have hc := weight_cards hp hq (I := I) (J := J) (R := R) (S := S) hw
  have e : (I ∪ J ∪ R)ᶜ ∩ (I ∪ J ∪ S)ᶜ = (I ∪ J ∪ (R ∪ S))ᶜ := by
    ext
    simp only [mem_inter, mem_compl, mem_union]
    tauto
  have hsum := card_union_add_card_inter R S
  have htot := card_union_add_card_inter (I ∪ J ∪ (R ∪ S)) (I ∪ J ∪ (R ∪ S))ᶜ
  simp only [← sup_eq_union, ← inf_eq_inter, sup_compl_eq_top,
    inf_compl_eq_bot, top_eq_univ, bot_eq_empty, card_empty, card_univ, Fintype.card_fin] at htot
  simp only [sup_eq_union] at htot
  rw [card_union_of_disjoint hr.1, card_union_of_disjoint hr.2] at htot
  simp only [meetSize, flip, e]
  omega

private lemma dual_overlap (hp : sector N ψ) (hq : sector M φ) :
    (1 + X) ^ (N + M) * overlaps (hole ψ) (hole φ) = (1 + X) ^ d * overlaps ψ φ := by
  rw [grouped, grouped, mul_sum, mul_sum]
  symm
  refine sum_bij' (fun p _ => flip p) (fun p _ => flip p) flip_valid flip_valid flip_twice
    flip_twice ?_
  intro p h
  have he : (flip p).1 = p.1 := by obtain ⟨i,j,r,s⟩ := p; rfl
  rw [flip_wt ψ φ p h, he]
  by_cases hz : wt ψ φ p = 0
  · simp [hz]
  have hv := meet_flip hp hq p h hz
  rw [mul_left_comm, ← pow_add, mul_left_comm ((1 + X : ℝ[X]) ^ (N+M)), ← pow_add, hv]

private lemma amp_swap (ψ : State d) (I R : Config d) :
    amplitude ψ R I = (-1 : ℂ) ^ (I.card * R.card) * amplitude ψ I R := by
  by_cases h : Disjoint I R
  · simp only [amplitude, h, h.symm, ite_true, union_comm R I, ← sh_swap h]
    ring_nf
    simp [sh_sq]
  · simp [amplitude, h, (not_congr disjoint_comm).mp h]

private lemma weight_swap (hp : sector N ψ) (I J R S : Config d) :
    weight ψ ψ R S I J = weight ψ ψ I J R S := by
  by_cases hi : I.card = J.card
  · unfold weight
    rw [amp_swap ψ I R, amp_swap ψ I S, amp_swap ψ J S, amp_swap ψ J R, hi]
    simp only [map_mul, map_pow, map_neg, map_one]
    congr 1
    ring_nf
    norm_num
  · have h1 : weight ψ ψ I J R S = 0 := by
      by_contra hn
      have := weight_cards hp hp hn
      omega
    have h2 : weight ψ ψ R S I J = 0 := by
      by_contra hn
      have := weight_cards hp hp hn
      omega
    exact h2.trans h1.symm

private lemma coeff_sum_wt (ψ : State d) (k : ℕ) :
    (overlaps ψ ψ).coeff k = ∑ p ∈ legal, if p.1.card = k then wt ψ ψ p else 0 := by
  rw [expand, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, eq_comm (a := k)]

private lemma symmetric_cut (hp : sector N ψ) {k : ℕ} (hk : k ≤ N) :
    (overlaps ψ ψ).coeff k = (overlaps ψ ψ).coeff (N-k) := by
  rw [coeff_sum_wt, coeff_sum_wt]
  let rev : Frame d → Frame d := fun p => (p.2.2.1,p.2.2.2,p.1,p.2.1)
  have hm (p : Frame d) (h : p ∈ legal) : rev p ∈ legal := by
    simp only [legal, mem_filter, mem_univ, true_and, rev] at h ⊢
    exact h.symm
  refine sum_bij' (fun p _ => rev p) (fun p _ => rev p) hm hm (fun _ _ => rfl)
    (fun _ _ => rfl) ?_
  rintro ⟨I,J,R,S⟩ _
  simp only [wt, rev, weight_swap hp I J R S]
  by_cases hz : weight ψ ψ I J R S = 0
  · simp [hz]
  have h := (weight_cards hp hp hz).1
  split <;> split <;> first | rfl | omega

private lemma cut_zero_above (hp : sector N ψ) {k : ℕ} (hk : N < k) :
    (overlaps ψ ψ).coeff k = 0 := by
  rw [coeff_sum_wt]
  apply sum_eq_zero
  rintro ⟨I,J,R,S⟩ _
  simp only [wt]
  split
  · by_contra h
    have := (weight_cards hp hp h).1
    omega
  · rfl

private lemma marginal_eq_zero (hp : sector N ψ) (hne : I.card ≠ J.card) :
    marginal ψ I J = 0 := by
  unfold marginal
  apply sum_eq_zero
  intro R _
  unfold amplitude
  by_cases hi : Disjoint I R
  · by_cases hj : Disjoint J R
    · by_cases he : (I ∪ R).card = N
      · have hz : (J ∪ R).card ≠ N := by
          rw [card_union_of_disjoint hi] at he
          rw [card_union_of_disjoint hj]; omega
        simp [hp.1 _ hz]
      · simp [hp.1 _ he]
    · simp [hj]
  · simp [hi]

private lemma marginal_empty (hp : sector N ψ) : marginal ψ ∅ ∅ = 1 := by
  have he := congrArg (fun x : ℝ => (x : ℂ)) hp.2
  simpa [marginal, amplitude, shuffle, Complex.mul_conj, Complex.sq_norm] using he

private lemma coeff_zero (hp : sector N ψ) : (overlaps ψ ψ).coeff 0 = 1 := by
  simp only [overlaps, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_eq_single (∅ : Config d)]
  · rw [sum_eq_single (∅ : Config d)]
    · simp [marginal_empty hp]
    · intro J _ hj
      have hne : (∅ : Config d).card ≠ J.card := by simp [eq_comm, hj]
      simp [marginal_eq_zero hp hne]
    · simp
  · intro I _ hi
    have hne : 0 ≠ I.card := by simp [eq_comm,hi]
    simp [hne]
  · simp

private lemma hole_sector (hp : sector N ψ) : sector (d-N) (hole ψ) := by
  have hc := FermionicCLR.c02_hodge_particle_hole_and_disjoint_slater
  refine ⟨hc.1 d N ψ hp.1, ?_⟩
  have he (I : Config d) : ‖hole ψ I‖ ^ 2 = ‖ψ Iᶜ‖ ^ 2 := by simp [hole]
  simp_rw [he]
  exact (Equiv.sum_comp (⟨fun I : Config d => Iᶜ, fun I => Iᶜ, compl_compl, compl_compl⟩ : Config d ≃ Config d) (fun I => ‖ψ I‖ ^ 2)).trans hp.2

private def gapPoly (N : ℕ) (ψ : State d) : ℝ[X] := (1+X)^N - overlaps ψ ψ

private lemma gap_coeff (k : ℕ) :
    (gapPoly N ψ).coeff k = deficit N ψ k := by
  rw [gapPoly, coeff_sub, coeff_one_add_X_pow]; rfl

private lemma gap_zero (hp : sector N ψ) : (gapPoly N ψ).coeff 0 = 0 := by
  rw [gap_coeff, deficit, coeff_zero hp]; simp

private lemma gap_dual (hN : N ≤ d) (hp : sector N ψ) :
    (1 + X) ^ (N + N) * gapPoly (d-N) (hole ψ) =
      (1 + X) ^ d * gapPoly N ψ := by
  unfold gapPoly
  rw [mul_sub, mul_sub, dual_overlap hp hp, ← pow_add, ← pow_add]
  rw [show N+N+(d-N) = d+N by omega]

private lemma coeff_first (n : ℕ) (P : ℝ[X]) (h0 : P.coeff 0 = 0) :
    ((1+X)^n * P).coeff 1 = P.coeff 1 ∧
    ((1+X)^n * P).coeff 2 = P.coeff 2 + n * P.coeff 1 := by
  constructor <;> rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    norm_num [sum_range_succ, coeff_one_add_X_pow, h0, Nat.choose_one_right]

private lemma first_laws (hN : N ≤ d) (hp : sector N ψ) :
    deficit (d-N) (hole ψ) 1 = deficit N ψ 1 ∧
    deficit (d-N) (hole ψ) 2 = deficit N ψ 2 + ((d : ℝ) - 2 * N) * deficit N ψ 1 := by
  have hl := coeff_first (N+N) _ (gap_zero (hole_sector hp))
  have hr := coeff_first d _ (gap_zero hp)
  rw [gap_dual hN hp] at hl
  have h1 := hl.1.symm.trans hr.1
  have h2 := hl.2.symm.trans hr.2
  simp only [gap_coeff, Nat.cast_add] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h1] at h2
  linarith

private lemma gap_above (hp : sector N ψ) (k : ℕ) (hk : N < k) :
    (gapPoly N ψ).coeff k = 0 := by
  rw [gap_coeff, deficit, Nat.choose_eq_zero_of_lt hk, cut_zero_above hp hk]
  simp

private lemma gap_symm (hp : sector N ψ) (k : ℕ) (hk : k ≤ N) :
    (gapPoly N ψ).coeff (N-k) = (gapPoly N ψ).coeff k := by
  rw [gap_coeff, gap_coeff, deficit, deficit, Nat.choose_symm hk, ← symmetric_cut hp hk]

private lemma gap_top (hp : sector N ψ) : (gapPoly N ψ).coeff N = 0 := by
  simpa [gap_zero hp] using gap_symm hp 0 (Nat.zero_le _)

private lemma few_holes (hp : sector N ψ) (hn : N ≤ 3) :
    (1+X)^2 * gapPoly N ψ = (1+X)^N * C (deficit N ψ 1) * X := by
  have h1 : (gapPoly N ψ).coeff 1 = deficit N ψ 1 := gap_coeff _
  interval_cases N
  · have he : gapPoly 0 ψ = 0 := by
      ext k
      cases k with
      | zero => rw [gap_zero hp, Polynomial.coeff_zero]
      | succ k => rw [gap_above hp _ (by omega), Polynomial.coeff_zero]
    rw [← h1, he]; simp
  · have he : gapPoly 1 ψ = 0 := by
      ext k
      by_cases h : 1 < k
      · rw [gap_above hp k h]; simp
      interval_cases k
      · simp [gap_zero hp]
      · simp [gap_top hp]
    rw [← h1, he]; simp
  · have he : gapPoly 2 ψ = C (deficit 2 ψ 1) * X := by
      ext k
      rw [coeff_C_mul_X]
      by_cases h : 2 < k
      · rw [gap_above hp k h]; simp [show k ≠ 1 by omega]
      interval_cases k <;> simp [gap_zero hp, gap_top hp, h1]
    rw [he]; ring
  · have he : gapPoly 3 ψ = (1+X) * C (deficit 3 ψ 1) * X := by
      have h2 : (gapPoly 3 ψ).coeff 2 = deficit 3 ψ 1 := (gap_symm hp 1 (by decide)).trans h1
      ext k
      cases k with
      | zero => rw [gap_zero hp, coeff_mul_X_zero]
      | succ k =>
        rw [coeff_mul_X, coeff_mul_C, coeff_add, coeff_one, coeff_X]
        by_cases h : 2 < k
        · rw [gap_above hp (k+1) (by omega)]
          simp [show k ≠ 0 by omega, show 1 ≠ k by omega]
        interval_cases k <;> norm_num [h1, h2, gap_top hp]
    rw [he]; ring

private lemma exact_cut (hp : sector N ψ) (hN : N ≤ d) (hn : 3 ≤ N) (hh : d-N ≤ 3)
    (k : ℕ) (hk : 1 ≤ k) :
    deficit N ψ k = ((N-2).choose (k-1) : ℝ) * deficit N ψ 1 := by
  let B := (1 + X : ℝ[X])
  have hB : B ≠ 0 := by
    intro h
    have := congrArg (fun P : ℝ[X] => P.coeff 0) h
    simp [B] at this
  have hmain : gapPoly N ψ = B ^ (N-2) * C (deficit N ψ 1) * X := by
    apply mul_left_cancel₀ (pow_ne_zero (d+2) hB)
    have e1 : B^(d+2) = B^2 * B^d := by rw [← pow_add, Nat.add_comm d 2]
    rw [e1, mul_assoc, ← gap_dual hN hp, mul_left_comm, few_holes (hole_sector hp) hh,
      (first_laws hN hp).1]
    change B^(N+N) * (B^(d-N) * _ * _) = _
    simp only [← mul_assoc, ← pow_add]
    rw [show N + N + (d-N) = 2 + d + (N-2) by omega]
  rw [← gap_coeff, hmain]
  cases k with
  | zero => omega
  | succ k =>
    rw [coeff_mul_X, coeff_mul_C, coeff_one_add_X_pow, Nat.succ_sub_one]

open FermionicCLR

private def columns (ψ : State d) : Matrix (Config d) (Fin d) ℂ :=
  Matrix.of fun S i => annih i ψ S

private def gram (ψ : State d) := (columns ψ)ᴴ * columns ψ

private lemma gram_entry (ψ : State d) (i j : Fin d) :
    gram ψ i j = fockInner (annih i ψ) (annih j ψ) := by
  simp [gram, columns, Matrix.mul_apply, fockInner]

private lemma inner_unit (hp : sector N ψ) : fockInner ψ ψ = 1 := by
  unfold fockInner
  have h := congrArg (fun r : ℝ => (r : ℂ)) hp.2
  rw [Complex.ofReal_one, Complex.ofReal_sum] at h
  rw [← h]
  exact sum_congr rfl fun I _ => by rw [mul_comm, Complex.mul_conj, Complex.sq_norm]

private lemma gram_dual (hp : sector N ψ) : gram (hole ψ) + gram ψ = 1 := by
  have car := c01_fock_car_slater_and_majtey_obstruction
  have hd := c02_hodge_particle_hole_and_disjoint_slater
  ext i j
  rw [Matrix.add_apply, gram_entry, gram_entry]
  change fockInner (annih i (hodgeStar ψ)) (annih j (hodgeStar ψ)) + _ = _
  rw [hd.2.2.1, hd.2.2.1, hd.2.1]
  have hconj (x y : State d) : starRingEnd ℂ (fockInner x y) = fockInner y x := by
    simp [fockInner, mul_comm]
  rw [← car.2.1 d j (creat i ψ) ψ, hconj, car.2.1 d i ψ]
  unfold fockInner
  rw [← sum_add_distrib]
  have e := fun S => (car.1 d j i ψ S).2.2
  rw [Matrix.one_apply]
  have he : (∑ S, (starRingEnd ℂ (ψ S) * annih j (creat i ψ) S +
      starRingEnd ℂ (ψ S) * creat i (annih j ψ) S)) =
      ∑ S, starRingEnd ℂ (ψ S) * (if j = i then ψ S else 0) := by
    refine sum_congr rfl fun S _ => ?_
    rw [← mul_add, e S]
  rw [he]
  by_cases h : i = j
  · subst j
    simpa [fockInner] using inner_unit hp
  · simp [h, Ne.symm h]

private lemma gram_trace (hp : sector N ψ) : (gram ψ).trace = (N : ℂ) := by
  have car := c01_fock_car_slater_and_majtey_obstruction
  have he (i : Fin d) (S : Config d) :
      creat i (annih i ψ) S = if i ∈ S then ψ S else 0 := by
    by_cases h : i ∈ S
    · simp only [creat, annih, h, ite_true, notMem_erase, ite_false, insert_erase h, jwSign]
      rw [← mul_assoc, ← sq, ← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    · simp [creat, h]
  have hcount (S : Config d) :
      (∑ i : Fin d, starRingEnd ℂ (ψ S) * creat i (annih i ψ) S) =
        (N : ℂ) * (starRingEnd ℂ (ψ S) * ψ S) := by
    simp_rw [he, mul_ite, mul_zero]
    rw [← sum_filter, show univ.filter (fun i : Fin d => i ∈ S) = S by ext; simp, sum_const,
      nsmul_eq_mul]
    by_cases hc : S.card = N
    · rw [hc]
    · simp [hp.1 S hc]
  change (∑ i, gram ψ i i) = _
  simp_rw [gram_entry, car.2.1 d _ ψ]
  unfold fockInner
  rw [sum_comm]
  simp_rw [hcount, ← mul_sum]
  change (N : ℂ) * fockInner ψ ψ = _
  rw [inner_unit hp, mul_one]

private lemma first_entry (ψ : State d) (i j : Fin d) :
    marginal ψ {i} {j} = gram ψ j i := by
  have he (l : Fin d) (S : Config d) : amplitude ψ {l} S = annih l ψ S := by
    by_cases h : l ∈ S <;> simp [amplitude, shuffle, annih, jwSign, h, singleton_union]
  rw [gram_entry]
  simp only [marginal, fockInner, he, mul_comm]

private lemma singles (f : Config d → ℝ) :
    (∑ I ∈ univ.filter (fun I : Config d => I.card = 1), f I) =
      ∑ i : Fin d, f {i} := by
  symm
  refine sum_bij (fun i _ => ({i} : Config d)) (by simp) ?_ ?_ (by simp)
  · intro i _ j _ hij
    simpa using hij
  · intro I hi
    obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_filter.mp hi).2
    exact ⟨i,mem_univ _,rfl⟩

private lemma first_trace (hp : sector N ψ) :
    (overlaps ψ ψ).coeff 1 = (gram ψ * gram ψ).trace.re := by
  let f := fun I J => (marginal ψ I J * marginal ψ J I).re
  have e : (overlaps ψ ψ).coeff 1 =
      ∑ I ∈ univ.filter (fun I : Config d => I.card = 1), ∑ J, f I J := by
    simp only [overlaps, finsetSum_coeff, coeff_C_mul_X_pow, sum_filter, f]
    refine sum_congr rfl fun I _ => ?_
    by_cases he : I.card = 1 <;> simp [he, eq_comm]
  rw [e, singles]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  have hf : (∑ J, f {i} J) = ∑ J ∈ univ.filter (fun J : Config d => J.card = 1), f {i} J := by
    symm
    apply sum_subset (filter_subset _ _)
    intro J _ hj
    have hne : J.card ≠ ({i} : Config d).card := by simpa using hj
    simp [f, marginal_eq_zero hp hne]
  rw [hf, singles]
  refine sum_congr rfl fun j _ => ?_
  simp only [f, first_entry, mul_comm]

private lemma first_nonnegative (hp : sector N ψ) : 0 ≤ deficit N ψ 1 := by
  have hA := Matrix.posSemidef_conjTranspose_mul_self (columns ψ)
  have hpos := (hA.mul_mul_conjTranspose_same (columns (hole ψ))).trace_nonneg
  rw [Matrix.trace_mul_cycle] at hpos
  change 0 ≤ (gram (hole ψ) * gram ψ).trace at hpos
  rw [show gram (hole ψ) = 1 - gram ψ from eq_sub_of_add_eq (gram_dual hp), Matrix.sub_mul,
    Matrix.one_mul, Matrix.trace_sub, gram_trace hp] at hpos
  rw [deficit, first_trace hp, Nat.choose_one_right]
  simpa using (Complex.nonneg_iff.mp hpos).1

end FermionCuts
end

@[expose] public section
noncomputable section
namespace FermionCuts

open Polynomial
open scoped BigOperators

/-- For a normalized pure N-fermion state on d orbitals, dualizing both
states in an overlap gives the stated polynomial identity for every second
normalized M-fermion state. The one- and two-particle deficit laws require
no choice of natural orbitals. For N ≥ 3 and at most three holes, every
proper nonempty cut has the indicated exact nonnegative deficit. -/
theorem all_cut_particle_hole (d N : ℕ) (hN : N ≤ d) (ψ : State d) (hψ : sector N ψ) :
    (∀ (M : ℕ), M ≤ d → ∀ φ : State d, sector M φ →
      (1 + X) ^ (N + M) * overlaps (hole ψ) (hole φ) = (1 + X) ^ d * overlaps ψ φ) ∧
    deficit (d-N) (hole ψ) 1 = deficit N ψ 1 ∧
    deficit (d-N) (hole ψ) 2 = deficit N ψ 2 + ((d : ℝ) - 2 * N) * deficit N ψ 1 ∧
    (3 ≤ N → d-N ≤ 3 → ∀ k, 1 ≤ k → k < N →
      deficit N ψ k = ((N-2).choose (k-1) : ℝ) * deficit N ψ 1 ∧
      0 ≤ deficit N ψ k) := by
  refine ⟨fun _ _ φ hφ => dual_overlap hψ hφ, (first_laws hN hψ).1,
    (first_laws hN hψ).2, ?_⟩
  intro hn hh k hk _
  have h := exact_cut hψ hN hn hh k hk
  exact ⟨h, by rw [h]; exact mul_nonneg (Nat.cast_nonneg _) (first_nonnegative hψ)⟩

end FermionCuts
