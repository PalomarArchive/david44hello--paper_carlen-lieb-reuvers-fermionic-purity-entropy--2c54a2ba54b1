-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Finite-Dimensional Fermionic Fock Space (`FermionicCLR.Core.FockSpace`)

Concrete occupation-basis fermionic Fock space `Fock d = Finset (Fin d) → ℂ` on `d`
orthonormal single-particle orbitals, equipped with:
- Jordan–Wigner creation and annihilation operators `creat`, `annih`;
- one- and two-body Gram matrices `gamma1`, `Hmat`, occupations `occ`, `pij`,
  Hartree–Fock reference `H0mat`, truncated cumulant `Cmat`, purities `P1`, `P2`,
  deficits `Delta1`, `D2`, and cumulant norm squared `Lcum`;
- the two-particle quadratic form `gamma2Quad` and `rho2Quad`, single-particle
  wedge states `wedge2`, Slater determinants `slaterState`, the exact antiunitary
  Hodge star `hodgeStar`, the $N = 4, d = 8$ uniform AGP obstruction state
  `agp48State` and geminal `agp48Geminal` (Proposition 2.1), and the disjoint-Slater
  cumulant witness `disjointSlaterSuperpos` (Open Question 7.3).
-/

@[expose] public section

open scoped BigOperators

namespace FermionicCLR

/-- Concrete finite-dimensional fermionic Fock space on `d` orthonormal orbitals,
indexed by occupation subsets `S : Finset (Fin d)`. -/
abbrev Fock (d : ℕ) := Finset (Fin d) → ℂ

/-- A Fock-space vector lies in the `N`-particle exterior sector `⋀^N ℂ^d`. -/
def IsNParticle (d N : ℕ) (ψ : Fock d) : Prop :=
  ∀ S : Finset (Fin d), S.card ≠ N → ψ S = 0

/-- Standard inner product on `Fock d`, linear in the second slot (Section 1.2, 4.1). -/
def fockInner {d : ℕ} (ψ φ : Fock d) : ℂ :=
  ∑ S : Finset (Fin d), starRingEnd ℂ (ψ S) * φ S

/-- Squared Euclidean norm on `Fock d`. -/
noncomputable def fockNormSq {d : ℕ} (ψ : Fock d) : ℝ :=
  ∑ S : Finset (Fin d), ‖ψ S‖ ^ 2

/-- Unit-norm predicate on `Fock d`. -/
def IsUnitState {d : ℕ} (ψ : Fock d) : Prop :=
  fockNormSq ψ = 1

/-- Jordan–Wigner sign `(-1)^{#{j ∈ S : j < i}}`. -/
def jwSign {d : ℕ} (S : Finset (Fin d)) (i : Fin d) : ℂ :=
  (-1 : ℂ) ^ ((S.filter (· < i)).card)

/-- Fermionic annihilation operator `a_i` on `Fock d`. -/
def annih {d : ℕ} (i : Fin d) (ψ : Fock d) : Fock d :=
  fun S => if i ∈ S then 0 else jwSign S i * ψ (insert i S)

/-- Fermionic creation operator `a_i†` on `Fock d`. -/
def creat {d : ℕ} (i : Fin d) (ψ : Fock d) : Fock d :=
  fun S => if i ∈ S then jwSign (S.erase i) i * ψ (S.erase i) else 0

/-- Basis Slater determinant `e_S` for orbital subset `S`. -/
def slaterState {d : ℕ} (S : Finset (Fin d)) : Fock d :=
  fun T => if T = S then 1 else 0

/-- Fock vacuum `|0⟩ = slaterState ∅`. -/
def vacuum (d : ℕ) : Fock d :=
  slaterState (∅ : Finset (Fin d))

/-- One-body annihilation Gram matrix `A_{ij} = ⟨a_i ψ, a_j ψ⟩`. -/
def gamma1 {d : ℕ} (ψ : Fock d) (i j : Fin d) : ℂ :=
  fockInner (annih i ψ) (annih j ψ)

/-- Orbital occupation `x_i = ‖a_i ψ‖²`. -/
noncomputable def occ {d : ℕ} (ψ : Fock d) (i : Fin d) : ℝ :=
  fockNormSq (annih i ψ)

/-- Natural-orbital predicate: `A` is diagonal. -/
def IsNaturalBasis {d : ℕ} (ψ : Fock d) : Prop :=
  ∀ i j : Fin d, i ≠ j → gamma1 ψ i j = 0

/-- One-particle purity `P₁(ψ) = ‖Γ₁(ψ)‖_HS²`. -/
noncomputable def P1 {d : ℕ} (ψ : Fock d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ‖gamma1 ψ i j‖ ^ 2

/-- One-particle purity deficit `Δ(ψ) = N - P₁(ψ)`. -/
noncomputable def Delta1 {d : ℕ} (N : ℕ) (ψ : Fock d) : ℝ :=
  (N : ℝ) - P1 ψ

/-- Ordered-pair two-body Gram matrix `H_{kl,mn} = ⟨a_l a_k ψ, a_n a_m ψ⟩`
(Christiansen convention, Eq. (1.2) / Section 4.1). -/
def Hmat {d : ℕ} (ψ : Fock d) (p q : Fin d × Fin d) : ℂ :=
  fockInner (annih p.2 (annih p.1 ψ)) (annih q.2 (annih q.1 ψ))

/-- Joint two-orbital occupation `p_{ij} = ‖a_j a_i ψ‖²`. -/
noncomputable def pij {d : ℕ} (ψ : Fock d) (i j : Fin d) : ℝ :=
  fockNormSq (annih j (annih i ψ))

/-- Two-particle purity `P₂(ψ) = Tr(Γ₂²) = (1/4) ‖H‖_HS²`. -/
noncomputable def P2 {d : ℕ} (ψ : Fock d) : ℝ :=
  (1 / 4 : ℝ) * ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, ‖Hmat ψ p q‖ ^ 2

/-- Two-particle purity deficit `D₂(ψ) = C(N, 2) - P₂(ψ)`. -/
noncomputable def D2 {d : ℕ} (N : ℕ) (ψ : Fock d) : ℝ :=
  (Nat.choose N 2 : ℝ) - P2 ψ

/-- Hartree–Fock reference two-body matrix `H₀ = (I - S)(A ⊗ A)`. -/
def H0mat {d : ℕ} (ψ : Fock d) (p q : Fin d × Fin d) : ℂ :=
  gamma1 ψ p.1 q.1 * gamma1 ψ p.2 q.2 - gamma1 ψ p.1 q.2 * gamma1 ψ p.2 q.1

/-- Truncated two-body cumulant `C = γ₂^{Ψ,T} = H - H₀`. -/
def Cmat {d : ℕ} (ψ : Fock d) (p q : Fin d × Fin d) : ℂ :=
  Hmat ψ p q - H0mat ψ p q

/-- Squared Hilbert–Schmidt norm of the truncated two-body cumulant `L = ‖C‖_HS²`. -/
noncomputable def Lcum {d : ℕ} (ψ : Fock d) : ℝ :=
  ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, ‖Cmat ψ p q‖ ^ 2

/-- Antisymmetric ordered-pair amplitude `⟨a_i† a_j† |0⟩, φ⟩` of a 2-particle vector `φ`. -/
def pairAmp {d : ℕ} (φ : Fock d) (p : Fin d × Fin d) : ℂ :=
  fockInner (creat p.1 (creat p.2 (vacuum d))) φ

/-- Quadratic form `⟨φ | Γ₂(ψ) | φ⟩` on 2-particle vectors `φ ∈ ⋀^2 ℂ^d`, using the
physical transpose convention `(Γ₂)_{p, q} = H_{q, p}` (Section 4.1). -/
noncomputable def gamma2Quad {d : ℕ} (ψ φ : Fock d) : ℂ :=
  (1 / 4 : ℂ) * ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
    starRingEnd ℂ (pairAmp φ p) * Hmat ψ q p * pairAmp φ q

/-- Normalized two-particle RDM quadratic form `⟨φ | ρ₂(ψ) | φ⟩ = ⟨φ | Γ₂(ψ) | φ⟩ / C(N, 2)`. -/
noncomputable def rho2Quad {d : ℕ} (N : ℕ) (ψ φ : Fock d) : ℂ :=
  gamma2Quad ψ φ / (Nat.choose N 2 : ℂ)

/-- Single-particle wedge state `u ∧ v ∈ ⋀^2 ℂ^d` for orbital vectors `u, v : Fin d → ℂ`. -/
def wedge2 {d : ℕ} (u v : Fin d → ℂ) : Fock d :=
  fun S => ∑ i : Fin d, ∑ j : Fin d, (u i * v j) * creat i (creat j (vacuum d)) S

/-- Orthonormality of two single-particle orbital vectors `u, v ∈ ℂ^d`. -/
def IsOrthonormalPair {d : ℕ} (u v : Fin d → ℂ) : Prop :=
  (∑ i : Fin d, ‖u i‖ ^ 2 = 1) ∧
  (∑ i : Fin d, ‖v i‖ ^ 2 = 1) ∧
  (∑ i : Fin d, starRingEnd ℂ (u i) * v i = 0)

/-- Sign `(-1)^{∑_{j ∈ S} j}` making `annih i (hodgeStar ψ) = hodgeStar (creat i ψ)` exact. -/
def hodgeSign {d : ℕ} (S : Finset (Fin d)) : ℂ :=
  (-1 : ℂ) ^ (∑ j ∈ S, (j : ℕ))

/-- Antiunitary Hodge star `⋆ : ⋀^N ℂ^d → ⋀^{d-N} ℂ^d` (Theorem 1.3(2), Section 4.9). -/
def hodgeStar {d : ℕ} (ψ : Fock d) : Fock d :=
  fun S => starRingEnd ℂ (ψ Sᶜ) * hodgeSign S

/-- The `r`-th disjoint orbital pair `{2r, 2r+1} ⊆ Fin 8` in Proposition 2.1. -/
def agpPair (r : Fin 4) : Finset (Fin 8) :=
  {⟨2 * r.val, by omega⟩, ⟨2 * r.val + 1, by omega⟩}

/-- The unit geminal `v = (1/2) ∑_{r=1}^4 b_r ∈ ⋀^2 ℂ^8` in Proposition 2.1. -/
noncomputable def agp48Geminal : Fock 8 :=
  fun S => if ∃ r : Fin 4, S = agpPair r then (1 / 2 : ℂ) else 0

/-- The uniform AGP state `ψ = (1/√6) ∑_{r < s} b_r ∧ b_s ∈ ⋀^4 ℂ^8` in Proposition 2.1. -/
noncomputable def agp48State : Fock 8 :=
  fun S =>
    if ∃ r s : Fin 4, r < s ∧ S = agpPair r ∪ agpPair s then
      (1 / (Real.sqrt 6 : ℂ))
    else 0

/-- Left `N`-orbital block `{0, ..., N-1} ⊆ Fin (2N)` for Open Question 7.3. -/
def leftBlock (N : ℕ) : Finset (Fin (2 * N)) :=
  Finset.univ.filter (fun i => i.val < N)

/-- Right `N`-orbital block `{N, ..., 2N-1} ⊆ Fin (2N)` for Open Question 7.3. -/
def rightBlock (N : ℕ) : Finset (Fin (2 * N)) :=
  Finset.univ.filter (fun i => N ≤ i.val)

/-- Equal superposition `(e_1 ∧ ... ∧ e_N + e_{N+1} ∧ ... ∧ e_{2N}) / √2 ∈ ⋀^N ℂ^{2N}`
achieving `L / Δ = N - 1/2` (Open Question 7.3). -/
noncomputable def disjointSlaterSuperpos (N : ℕ) : Fock (2 * N) :=
  fun S =>
    if S = leftBlock N ∨ S = rightBlock N then (1 / (Real.sqrt 2 : ℂ)) else 0

end FermionicCLR
