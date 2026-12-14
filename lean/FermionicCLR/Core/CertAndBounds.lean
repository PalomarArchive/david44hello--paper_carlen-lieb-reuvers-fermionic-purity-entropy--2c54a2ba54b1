-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Analysis.Real.Sqrt

/-!
# Exact Rational Certificates, Stability Constants, and Combinatorial Polynomials
(`FermionicCLR.Core.CertAndBounds`)

Defines:
- the explicit dimension-free linear stability constant `cN` of Theorem 1.1;
- the four-variable cost function `costF` of Section 4.3 (Eq. (K8));
- the exact-rational certificate data structure `CertBranch` and the four rows
  `certBranch1`–`certBranch4` of Table 2, Table 3, and `close_two.py` (Appendix A);
- the Part II Wick purity polynomial `wickPoly k t b` of Lemma 6.4 (Eq. (F4));
- the discrete Shannon / von Neumann entropy `shannonEntropy` for finite spectra.
-/

@[expose] public section

open scoped BigOperators

namespace FermionicCLR

/-- Explicit dimension-free linear stability constant `c_N` in `D₂(ψ) ≥ c_N Δ(ψ)`
(Theorem 1.1). -/
noncomputable def cN (N : ℕ) : ℝ :=
  match N with
  | 3 => 1
  | 4 => 3 / 2 - 13 * Real.sqrt 6 / 24
  | 5 => 6 / 13
  | 6 => (583561061 : ℝ) / 193730715648
  | 7 => (49709 : ℝ) / 354294
  | n => ((17 : ℝ) * (n : ℝ) ^ 2 - 135 * (n : ℝ) + 51) / (84 * (n : ℝ) - 102)

/-- Four-variable cost function `f(w₁, w₂, w₃, w₄)` of Section 4.3. -/
noncomputable def costF (w1 w2 w3 w4 : ℝ) : ℝ :=
  w1 * w2 + w3 * w4 + (w1 + w2 + w3 + w4) / 2 - (w1 + w2) * (w3 + w4)

/-- Exact-rational parameter branch matching `check_case` in `close_two.py` (Appendix A)
and Tables 2–3 (Section 4.6). -/
structure CertBranch where
  particles : ℕ
  kappa : ℚ
  price : ℚ
  cap : ℚ
  split : ℚ
  limit : Option ℚ
  prior : Option ℚ
deriving DecidableEq, Repr

/-- `z = h + 2N` in rational arithmetic. -/
def certZ (B : CertBranch) : ℚ :=
  B.cap + 2 * (B.particles : ℚ)

/-- Target deficit slope `m_N = 2(N - 1)`. -/
def certTarget (B : CertBranch) : ℚ :=
  2 * ((B.particles : ℚ) - 1)

/-- Intercept `b` in `q ≤ b + a r` (`constant` in `close_two.py`). -/
def certConstant (B : CertBranch) : ℚ :=
  let base := B.kappa / (2 * B.price * (1 - B.price))
  match B.limit with
  | none => base + 2
  | some s => base + s + s ^ 2

/-- Slope `a` in `q ≤ b + a r` (`slope` in `close_two.py`). -/
def certSlope (B : CertBranch) : ℚ :=
  let base := 4 * (B.price / B.kappa + B.split / B.cap) / (1 - B.price)
  match B.limit with
  | none => base - 6 / certZ B
  | some _ => base

/-- Penalty coefficient `m_N / z²` in `φ(r) = (b + a r)(1 - m_N r / z²)`. -/
def certPenalty (B : CertBranch) : ℚ :=
  certTarget B / (certZ B) ^ 2

/-- Radius `r₀ = b / (4 - a)`. -/
def certRadius (B : CertBranch) : ℚ :=
  certConstant B / (4 - certSlope B)

/-- Upper bound `φ(r₀) = (b + a r₀)(1 - m_N r₀ / z²)`. -/
def certUpper (B : CertBranch) : ℚ :=
  (certConstant B + certSlope B * certRadius B) * (1 - certPenalty B * certRadius B)

/-- Exact rational slack `m_N - φ(r₀)`. -/
def certSlack (B : CertBranch) : ℚ :=
  certTarget B - certUpper B

/-- Complete rational assertion predicate of `check_case` in `close_two.py`. -/
def CertBranchValid (B : CertBranch) : Prop :=
  0 < B.kappa ∧
  0 < B.cap ∧
  0 < B.split ∧ B.split < 1 ∧
  0 < B.price ∧ B.price ≤ (1 : ℚ) / 2 ∧
  B.split * (2 - B.split) * B.kappa ≥ 2 * B.price * (1 - B.price) * B.cap ∧
  (match B.limit, B.prior with
   | none, none => True
   | some s, some p =>
       B.particles = 6 ∧ (1 : ℚ) / 2 ≤ s ∧ s ≤ 1 ∧
       3 ≤ p ∧ (p - 3) ^ 2 ≥ 9 - 8 * s ^ 2
   | _, _ => False) ∧
  0 < certSlope B ∧ certSlope B < 4 ∧
  certPenalty B * certRadius B < 1 ∧
  certPenalty B * (certConstant B + 2 * certSlope B * certRadius B) < certSlope B ∧
  0 < certSlack B

/-- Row 1 of Table 2 / `close_two.py`: `N = 6`, `‖H‖_op ≤ 5.46`. -/
def certBranch1 : CertBranch :=
  { particles := 6
    kappa := 11 / 4
    price := 11 / 40
    cap := 273 / 50
    split := 68 / 125
    limit := none
    prior := none }

/-- Row 2 of Table 2 / `close_two.py`: `N = 6`, `5.46 < ‖H‖_op ≤ 5.58`. -/
def certBranch2 : CertBranch :=
  { particles := 6
    kappa := 11 / 4
    price := 11 / 40
    cap := 279 / 50
    split := 141 / 250
    limit := some (61 / 100)
    prior := some (273 / 50) }

/-- Row 3 of Table 2 / `close_two.py`: `N = 6`, `5.58 < ‖H‖_op ≤ 6`. -/
def certBranch3 : CertBranch :=
  { particles := 6
    kappa := 11 / 4
    price := 11 / 40
    cap := 6
    split := 16 / 25
    limit := some (11 / 20)
    prior := some (279 / 50) }

/-- Row 4 of Table 2 / `close_two.py`: `N = 7`, all `‖H‖_op ≤ 7`. -/
def certBranch4 : CertBranch :=
  { particles := 7
    kappa := 7 / 2
    price := 3 / 10
    cap := 7
    split := 3 / 5
    limit := none
    prior := none }

/-- Part II Wick purity polynomial `W_k(t, b) = ∑_{0 ≤ 2j ≤ k} C(k, 2j) C(2j, j) 4^{-j} t^{k-2j} b^{2j}`
(Lemma 6.4, Eq. (F4)). -/
noncomputable def wickPoly (k : ℕ) (t b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k / 2 + 1),
    (Nat.choose k (2 * j) : ℝ) * ((Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j) *
      t ^ (k - 2 * j) * b ^ (2 * j)

/-- Discrete Shannon / von Neumann entropy `S(p) = - ∑_i p_i log(p_i)` (with `0 log 0 = 0`). -/
noncomputable def shannonEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  - ∑ i : ι, p i * Real.log (p i)

end FermionicCLR
