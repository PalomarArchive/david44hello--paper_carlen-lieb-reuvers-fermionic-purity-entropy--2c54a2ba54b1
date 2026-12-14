-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FermionicCLR.Core.FockSpace
public import FermionicCLR.Core.CertAndBounds

/-!
# Paper-Faithful Operator & Rigidity Interfaces (`FermionicCLR.Core.Interfaces`)

Minimal, paper-faithful interface structures connecting the unconditional algebraic,
combinatorial, exact-rational, Fock-space, and convexity/entropy engines of `c01`–`c10`
to the five headline theorems (`Theorems 1.1–1.5`) synthesized in `c11`. Every interface
structure is explicitly inhabited by concrete complete witnesses in `c12`.
-/

@[expose] public section

open scoped BigOperators

namespace FermionicCLR

/-- Section 4 operator-inequality bundle for a pure `N`-fermion state (`N ≥ 2`), recording
the quantities `Δ, L, D₂, hOp, xMax, r, q, avgf` satisfying the spectral projection and
deficit bounds of Sections 4.1–4.6 (`Eqs. (K5)–(K13)`). -/
structure TwoBodySpectralSystem where
  N : ℕ
  hN : 2 ≤ N
  Δ : ℝ
  L : ℝ
  D2 : ℝ
  hOp : ℝ
  xMax : ℝ
  r : ℝ
  q : ℝ
  avgf : ℝ
  hΔ : 0 ≤ Δ
  hL : 0 ≤ L
  hhOp_nonneg : 0 ≤ hOp
  hhOp_le_N : hOp ≤ N
  hxMax_mem : 0 ≤ xMax ∧ xMax ≤ 1
  hr_nonneg : 0 ≤ r
  hq_nonneg : 0 ≤ q
  /-- Zero-cumulant case (`L = 0`) yields `4 D₂ ≥ 2(N-1)Δ` from Eq. (K11). -/
  hD2_zero : L = 0 → 4 * D2 ≥ 2 * ((N : ℝ) - 1) * Δ
  /-- Positive-cumulant case (`L > 0`): Eqs. (K6), (K8), (K10), (K12), and (K13). -/
  hK10 :
    0 < L →
      ∀ (h κ u lam : ℝ),
        hOp ≤ h → h ≤ N →
        (if N = 6 then (11 : ℝ) / 4 ≤ κ else (if N = 7 then (7 : ℝ) / 2 ≤ κ else (N : ℝ) / 2 ≤ κ)) →
        0 < u → u < 1 →
        0 < lam → lam ≤ 1 →
        lam * (2 - lam) * κ ≥ 2 * u * (1 - u) * h →
        4 * r ≤ q ∧
        r ≤ (h + 2 * (N : ℝ)) / 4 ∧
        q ≤ κ / (2 * u * (1 - u)) + avgf + 4 / (1 - u) * (u / κ + lam / h) * r ∧
        L ≤ Δ * q ∧
        avgf ≤ 2 - 6 * r / (h + 2 * (N : ℝ)) ∧
        (∀ s : ℝ, 1 / 3 ≤ s → s ≤ 1 → xMax ≤ s → avgf ≤ s + s ^ 2) ∧
        4 * D2 ≥ 2 * ((N : ℝ) - 1) * Δ - L * (1 - 2 * ((N : ℝ) - 1) * r / (h + 2 * (N : ℝ)) ^ 2) ∧
        4 * D2 ≥ 2 * ((N : ℝ) - 1) * Δ - L
  /-- `N = 6` spectral ceiling Eq. (K13): `‖H‖_op ≤ 3 + √(9 - 8 x_max²)`. -/
  hK13 : N = 6 → hOp ≤ 3 + Real.sqrt (9 - 8 * xMax ^ 2)

/-- Small-`N` (`N ∈ {3, 4, 5, 6, 7}`) exterior-product and complex-Gaussian contraction
bundle covering Sections 4.7–4.8 (`N = 3, 4, 5` for `k = 2` and `N = 6, 7` middle cuts). -/
structure SmallNExteriorSystem where
  N : ℕ
  P1 : ℝ
  P2 : ℝ
  P3 : ℝ
  Δ : ℝ
  D2 : ℝ
  D3 : ℝ
  hΔ_def : Δ = (N : ℝ) - P1
  hD2_def : D2 = (Nat.choose N 2 : ℝ) - P2
  hD3_def : D3 = (Nat.choose N 3 : ℝ) - P3
  hΔ_nonneg : 0 ≤ Δ
  hN3 : N = 3 → P2 = P1
  /-- Non-circular `N = 4` supremum bootstrap (Section 4.7): there exists a
  supremum `Λ₄ ≥ 6` of `P₂` over unit 4-forms obeying the contraction inequality both for
  this state and for a maximizing sequence approaching `Λ₄`. -/
  hN4 : N = 4 →
    ∃ Λ4 : ℝ, 6 ≤ Λ4 ∧
      8 * (2 * Δ - D2) ≤ 4 * (1 + 13 * Real.sqrt Λ4 / 12) * Δ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ P2' Δ' D2' : ℝ,
          0 ≤ Δ' ∧ Δ' ≤ 4 ∧ D2' = 6 - P2' ∧ Λ4 - ε < P2' ∧
          8 * (2 * Δ' - D2') ≤ 4 * (1 + 13 * Real.sqrt Λ4 / 12) * Δ'
  hN5 : N = 5 → 18 * P2 ≤ (6 - 4 * ((1 : ℝ) / 6)) * (25 + P1) + ((1 : ℝ) / 6) * (16 * P1 + 4 * P2)
  hN6 : N = 6 →
    16 * P2 + 9 * P3 ≤ (10 - (30 : ℝ) / 13) * (36 + P1) + ((6 : ℝ) / 13) * (25 * P1 + 4 * P2) ∧
    0 ≤ 2 * Δ - 2 * D2 + D3
  hN7 : N = 7 → 32 * P3 ≤ 20 * (49 + P1)

/-- Section 5 three-body transfer & Schatten-4 bundle for a non-Slater pure state with `N ≥ 1000`. -/
structure ThreeBodyTransferSystem where
  N : ℕ
  hN : 1000 ≤ N
  Δ : ℝ
  hΔ : 0 < Δ
  P1 : ℝ
  P2 : ℝ
  P3 : ℝ
  D2 : ℝ
  D3 : ℝ
  τ2 : ℝ
  τ3 : ℝ
  L : ℝ
  v : ℝ
  s3 : ℝ
  s4 : ℝ
  h : ℝ
  J : ℝ
  RH : ℝ
  TpH : ℝ
  J0 : ℝ
  trH3 : ℝ
  trAZH : ℝ
  trKH3 : ℝ
  P1zeta : ℝ
  hP1_def : P1 = (N : ℝ) - Δ
  hP1_pos : 0 < P1
  hD2_def : D2 = (Nat.choose N 2 : ℝ) - P2
  hD3_def : D3 = (Nat.choose N 3 : ℝ) - P3
  hP3_nonneg : 0 ≤ P3
  hτ2_def : τ2 = ((N : ℝ) - 1) * Δ - D2
  hτ2_nonneg : 0 ≤ τ2
  hD3_transfer : D3 = (Nat.choose (N - 1) 2 : ℝ) * Δ - ((N : ℝ) - 2) * τ2 + τ3
  hτ3_cs : (4 * τ2) ^ 2 ≤ Δ * (36 * τ3 + 16 * τ2)
  hL_nonneg : 0 ≤ L
  hL_cumulant : L ≤ ((N : ℝ) + 14) * Δ
  hL_quad : L ≤ Δ * (2 + (1 + 2 * Real.sqrt 2) * Real.sqrt L)
  hv_nonneg : 0 ≤ v
  hv_var : 2 * v + v ^ 2 / P1 ^ 2 ≤ P1 * Δ
  hT4 : 4 * D2 = 2 * (N : ℝ) * Δ - 2 * ((N : ℝ) - 2 * s3 + s4) - L + 2 * (P1 * Δ - 2 * v)
  hs34 : (N : ℝ) - 2 * s3 + s4 ≤ (5 / 4 : ℝ) * Δ
  hJ_def : J = 4 * P2
  hh_bounds : 0 < h ∧ h ≤ N
  hRH_nonneg : 0 ≤ RH
  hTpH_nonneg : 0 ≤ TpH
  hJ0_nonneg : 0 ≤ J0
  hP1zeta_nonneg : 0 ≤ P1zeta
  /-- Uncentered cubic & Schatten-4 estimates in Regime II (`D₂ < (N/4 + 1/10) Δ`). -/
  hRegimeII :
    D2 < ((N : ℝ) / 4 + 1 / 10) * Δ →
      J ^ 2 / (N : ℝ) ≤ trH3 + 2 * trAZH + 4 * trKH3 ∧
      trKH3 ≤ TpH ∧
      RH ≤ 25 * (N : ℝ) ^ 2 * P1 ∧
      2 * trAZH ≤ 10 * (N : ℝ) * P1 ∧
      TpH ≤ Real.sqrt (J0 * (((N : ℝ) / 4) * TpH + RH) / 2) + RH / (N : ℝ) ∧
      trH3 + ((N : ℝ) / 2) * J0 ≤ ((N : ℝ) / 2 + h ^ 2 / (2 * (N : ℝ))) * J ∧
      Real.sqrt P1zeta ≤ ((N : ℝ) - 1) / h * Real.sqrt P1 ∧
      6 * Real.sqrt P3 ≤ 4 * (Real.sqrt 2 * (N : ℝ) * ((N : ℝ) - h + Real.sqrt P1) +
        2 * h * Real.sqrt P1zeta)

/-- Section 6 Part II abstract rigidity and local stability interface for a fixed cut `k ≥ 2`,
driving the unconditional sequential-contradiction proof of Theorem 1.5 (`c11`). -/
structure FixedCutRigidityInterface (k : ℕ) where
  State : ℕ → Type
  /-- Purity `P_k(ψ) = Tr(Γ_k(ψ)²)`. -/
  Pk : ∀ {N : ℕ}, State N → ℝ
  /-- One-particle deficit `Δ(ψ) = N - P₁(ψ)`. -/
  Delta : ∀ {N : ℕ}, State N → ℝ
  /-- Mean particle–hole excitation count `m(ψ) = N - ∑_{i=1}^N x_i`. -/
  excMean : ∀ {N : ℕ}, State N → ℝ
  hDelta_nonneg : ∀ {N : ℕ} (s : State N), 0 ≤ Delta s
  hm_bounds : ∀ {N : ℕ} (s : State N), 0 ≤ excMean s ∧ excMean s ≤ (N : ℝ)
  /-- Zero-excitation states (`m = 0`) are pure Slater determinants with `P_k = C(N, k)`. -/
  hSlater_zero : ∀ {N : ℕ} (s : State N), excMean s = 0 → Pk s = (Nat.choose N k : ℝ)
  /-- Lemma 6.4 (Rigidity at leading order): along any sequence with `N_n → ∞`,
  `limsup P_k / C(N,k) ≤ 1`, and `P_k / C(N,k) → 1` forces `Δ / N → 0`. -/
  hRigidity :
    ∀ (Nseq : ℕ → ℕ) (sseq : ∀ n, State (Nseq n)),
      (∀ M : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, M ≤ Nseq n) →
      (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
        Pk (sseq n) / (Nat.choose (Nseq n) k : ℝ) ≤ 1 + ε) ∧
      ((∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
        |Pk (sseq n) / (Nat.choose (Nseq n) k : ℝ) - 1| ≤ ε) →
        (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
          Delta (sseq n) / (Nseq n : ℝ) ≤ ε))
  /-- Lemma 6.5 (Local particle–hole stability): along any sequence with `N_n → ∞`,
  `Δ / N → 0`, and `m > 0`, `liminf D_k / (C(N-1, k-1) m) ≥ min(1/2, 2/k)`. -/
  hLocal :
    ∀ (Nseq : ℕ → ℕ) (sseq : ∀ n, State (Nseq n)),
      (∀ M : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, M ≤ Nseq n) →
      (∀ n, 0 < excMean (sseq n)) →
      (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, Delta (sseq n) / (Nseq n : ℝ) ≤ ε) →
      ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ((Nat.choose (Nseq n) k : ℝ) - Pk (sseq n)) /
          ((Nat.choose (Nseq n - 1) (k - 1) : ℝ) * excMean (sseq n)) ≥
          min ((1 : ℝ) / 2) (2 / (k : ℝ)) - ε

/-- Pure-to-mixed and purity-to-entropy lifting data for a finite ensemble of pure states
with `k`-RDM vectors in a finite-dimensional Hilbert space `ι → ℂ` and spectral distribution `evals`. -/
structure MixedStateRDMSystem (α ι σ : Type*) [Fintype α] [Fintype ι] [Fintype σ] where
  M : ℕ
  hM : 0 < M
  w : α → ℝ
  hw_pos : ∀ a, 0 < w a
  hw_sum : ∑ a : α, w a = 1
  rhoK : α → (ι → ℂ)
  isSlater : α → Prop
  /-- Pure-state sharp bound with unique Slater equality. -/
  hPure :
    ∀ a, (∑ i : ι, ‖rhoK a i‖ ^ 2) ≤ (1 : ℝ) / (M : ℝ) ∧
      ((∑ i : ι, ‖rhoK a i‖ ^ 2) = (1 : ℝ) / (M : ℝ) ↔ isSlater a)
  /-- Eigenvalues of the mixed `k`-RDM `ρ_k(ρ) = ∑_a w_a ρ_k(ψ_a)`. -/
  evals : σ → ℝ
  hevals_nonneg : ∀ s, 0 ≤ evals s
  hevals_sum : ∑ s : σ, evals s = 1
  hevals_sq : ∑ s : σ, (evals s) ^ 2 = ∑ i : ι, ‖∑ a : α, (w a : ℂ) * rhoK a i‖ ^ 2
  /-- Projection-spectrum property of a pure Slater `k`-RDM: when every component is Slater
  and all components share the same `k`-RDM, every positive eigenvalue equals `1 / M`. -/
  hSlaterFlat :
    (∀ a : α, isSlater a) → (∀ a b : α, rhoK a = rhoK b) →
      ∀ s : σ, 0 < evals s → evals s = (1 : ℝ) / (M : ℝ)

end FermionicCLR
