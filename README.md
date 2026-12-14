# Particle–hole duality across all fermionic cuts

Lean proves an identity for **all reduced-matrix overlaps of two pure states** in the same finite orbital space. Their particle numbers may differ. The identity gives the one- and two-particle purity deficit laws of Theorem 1.3(2) in any occupation basis.

For N ≥ 3 particles and at most three holes, it also gives an exact formula at every nonempty proper cut. The k-particle deficit is the one-particle deficit multiplied by the binomial coefficient choose(N−2,k−1). In particular, it is nonnegative.

[Paper](https://doi.org/10.5281/zenodo.25159988) · [Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

The comparison extends the finite-dimensional particle–hole argument in Section 4.9. General mixed states, infinite orbital spaces, entropy bounds and the unrestricted purity conjecture are outside this comparison.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
