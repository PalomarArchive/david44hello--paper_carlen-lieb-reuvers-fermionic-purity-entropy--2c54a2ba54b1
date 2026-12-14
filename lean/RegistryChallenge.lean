/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff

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
  sorry

end FermionCuts
