# From the two-particle identity to every cut

## The normalization

Take normalized pure states ψ and φ with N and M particles respectively on d orbitals. A configuration is a subset of the orbitals, read in increasing order. For disjoint sets I and R, the signed amplitude is the coefficient of their union times the sign of sorting I followed by R. It is zero on intersecting sets. The [statement](RegistryChallenge.lean) forms the marginal by summing products of these amplitudes against their complex conjugates over the spectator set R.

Only entries between equal-size sets survive. For a k-element cut this is the exterior normalization of [Section 4.1](https://doi.org/10.5281/zenodo.25159988). Every N-element configuration contributes to choose(N,k) diagonal terms, so the trace is choose(N,k). There is no extra ordered-pair factor. The coefficient of X^k in F(ψ,φ) is the real Hilbert–Schmidt overlap of the two k-particle matrices. For identical inputs it is the purity P_k. Write D_k = choose(N,k) − P_k.

## Why complementation gives a polynomial identity

Write B = 1+X. The [solution](RegistrySolution.lean) proves

```text
B^(N+M) F(star ψ, star φ) = B^d F(ψ,φ).
```

Here star takes the conjugate coefficient on the complementary configuration, multiplied by the Hodge sign. The exponents in the identity are nonnegative even when N+M exceeds d.

1. **Expand the two marginals.** Each term has cut sets I,J and two spectator sets. Put K = I ∩ J. Remove K from both cuts to leave disjoint U,V. Restore K to each spectator set to obtain R,S. These are disjoint from U ∪ V. The inverse construction chooses K inside R ∩ S.
2. **Sum the common cut.** In the product of four amplitudes, the extra shuffle signs from moving K cancel in pairs. Summing over K contributes X^|U| B^|R ∩ S|. The lemmas `move` and `grouped` give this calculation and its exact reindexing.
3. **Complement the spectators.** Complement R and S within the orbitals outside U ∪ V, obtaining R′ and S′. This is an involution. The Hodge phases and shuffle factors cancel in the fourfold product. For a nonzero term, N + M + |R′ ∩ S′| = d + |R ∩ S|. This accounts for both powers of B. See `flip_wt`, `meet_flip` and `dual_overlap`.

## Deficits and the role of three holes

For a single state let G = B^N − F(ψ,ψ). Its constant term vanishes. Put h = d−N and let G_h be the analogous deficit polynomial for the hole state. Then B^(2N) G_h = B^d G. Comparing the first two coefficients gives precisely the laws of Theorem 1.3(2).

```text
D_1(star ψ) = D_1(ψ)
D_2(star ψ) = D_2(ψ) + (d−2N) D_1(ψ).
```

Exchanging the cut and spectator indices gives equal purities at complementary cuts of a pure state. The hole deficit polynomial has zero constant and top coefficients and no terms above h. When h is at most three, symmetry determines everything from its first coefficient. For h = 0 or 1 it vanishes. For h = 2 it is D_1 X, and for h = 3 it is D_1 X B. Thus for N ≥ 3 and h ≤ 3, cancellation in the polynomial identity yields G = D_1 X B^(N−2). In particular, for 1 ≤ k < N,

```text
D_k = choose(N−2,k−1) D_1 ≥ 0.
```

For nonnegativity, the one-particle annihilation Gram matrix A has trace N. The hole Gram matrix equals I−A by the concrete anticommutation relations and adjunction. The trace of (I−A)A is nonnegative by a Gram factorization and cyclicity. It equals D_1. No diagonalization assumption enters this argument.

## Scope and checks

The paired overlap identity and the formula through three holes extend the paper's particle–hole argument. The comparison concerns pure states in finite dimension. It gives neither the general entropy theorem nor a sign for every higher deficit with four or more holes.

The [12 supporting statements](FermionicCLR/Paper/Statements.lean) are separate. The proof uses the concrete relations from [c01](FermionicCLR/LaneA/Sec2FockMajtey.lean) and the Hodge action from [c02](FermionicCLR/LaneA/Sec4HodgeDual.lean). The earlier deficit clause in c02 assumes a natural basis. The new proof derives both laws independently of that clause. In the [claim map](CLAIM_MAP.tsv), c08 and c10 include deductions with [explicit inputs](FermionicCLR/Core/Interfaces.lean). The numerical synthesis c11 requires the supplied systems, including the fixed-cut family. Its consistency examples in c12 do not establish those inputs for general physical states.

See [How to verify](README.md) and the [axiom probes](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice and quotient soundness. For extended comparison run `lake comparator --paranoid`. For separate replay of the library and solution run `bash scripts/kernel_replay.sh` with ripgrep, GNU time and the checkers installed. This uses the default and paranoid Lean checkers, Lean4Lean, NanoDa, con-leche and con-ron. The independent statement module is excluded.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
