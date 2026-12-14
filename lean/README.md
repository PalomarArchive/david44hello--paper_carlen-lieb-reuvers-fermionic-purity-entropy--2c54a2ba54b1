# Reduced-matrix overlaps under particle–hole duality

See [the paper](https://doi.org/10.5281/zenodo.25159988), Theorem 1.3(2) and Sections 1.2, 4.1 and 4.9.

The [single comparison](RegistryChallenge.lean) proves an identity for the overlap polynomial of two pure fermionic states in a common finite orbital space, allowing different particle numbers. It gives both printed deficit laws without assuming natural orbitals. For N ≥ 3 and at most three holes it gives the exact nonnegative deficit at every proper nonempty cut.

The [guide](WHAT_TO_READ.md) explains the normalization and the separate scope of the 12 supporting declarations. General entropy and unrestricted purity claims are outside the comparison.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate comparison placeholder. The proof and supporting library have none. The command checks the axiom dependencies of 13 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Run `lake comparator` here to compare the solution with the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
