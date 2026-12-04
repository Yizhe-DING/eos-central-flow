# Action drift and central-flow tracking at a simple stability threshold

**Yizhe Ding** · December 2026

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24842345.svg)](https://doi.org/10.5281/zenodo.24842345)

This repository is the formal (Lean 4) and numerical companion to the paper in [`paper/main.pdf`](paper/main.pdf).

## Summary

The setting is unit-step gradient descent

$$z_{k+1}=z_k-\nabla(g+\varepsilon h)(z_k)$$

near a curved valley of minimizers of $g$, at the moment when a single normal Hessian eigenvalue reaches the stability threshold $2$ (the edge of stability). The step is constant, the loss is smooth, and the tilt $\varepsilon h$ holds the sharpness at the threshold.

For bounded entry depth $E$ and a fixed slow horizon $k\varepsilon\le T$, **Theorem S** gives three estimates with the same constants:

- **Tracking.** The iterates follow the projected central flow: $|z_k-\gamma(Y(k\varepsilon))|\le C\sqrt{\varepsilon(1+E)}$.
- **Action drift.** The oscillator action obeys an absolute drift law, $|I_k-I_0\exp\int_0^{k\varepsilon}\kappa|\le C\sqrt\varepsilon$. The rate $\kappa$ is intrinsic: it contains covariant Hessians of sharpness and tilt, a correction from stable normal modes, and a transport term.
- **Second moment.** Windowed normal second moments converge to the rank-one limit $\sigma^2VV^\top$.

The paper also contains:

- three concrete instances of the full hypotheses: a flat five-dimensional embedding, a parabolic cylinder and a sphere;
- counterexamples showing which hypotheses are needed;
- standard-form results on exact two-cycles and exit times.

## Verification status

Every theorem stated as verified in the paper is proved in Lean 4 (`v4.37.0-rc1`) with Mathlib. There is no `sorry`, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

| What | Where |
|---|---|
| Main statement (`CoreStatement`) | `lean/EoS/R5FermiCoreStatement.lean` |
| Main proof (`EoS.R5.FermiCore.general_core`) | `lean/EoS/R5FermiCore.lean` |
| Main theorem, general and isometric forms | `lean/EoS/R5BoundedFermiChecks.lean` |
| Three concrete instances | `lean/EoS/R5FermiWitnessChecks.lean` |
| Counterexamples and seed obstructions | `lean/EoS/R5ConeChecks.lean`, `lean/EoS/ChecksR5.lean` |
| Standard-form two-cycles and exit law | `lean/EoS/ChecksR4.lean` |

`FROZEN_STATEMENTS.sha256` lists the SHA-256 hashes of the formal statement files. Each statement was fixed before its proof was written.

## Reproducing the verification

Requirements:

- [elan](https://github.com/leanprover/elan), the Lean toolchain manager;
- git;
- network access for the first run, to fetch Mathlib and its build cache.

Then run:

```bash
./verify.sh
```

The script runs four steps:

1. Downloads the Mathlib build cache with `lake exe cache get`.
2. Builds the development.
3. Runs the twelve check files.
4. Fails if any recorded theorem depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

Once the Mathlib cache is in place, the project's own modules take about ten minutes on a recent laptop.

## Layout

- `paper/`: LaTeX source and PDF.
- `lean/`: the Lean project. `lake-manifest.json` pins Mathlib and its dependencies.
- `numerics/`: arbitrary-precision experiments.
  - Most scripts need only the Python standard library.
  - Figures use ReportLab.
  - `r4_orbits.cpp` needs C++17 and GMP.
  - The accompanying notes are in Chinese.
- `FROZEN_STATEMENTS.sha256`: hashes of the frozen statement files.

## Use of AI tools

This work was produced with AI agents.

- **The author** chose the problem and validated each stage. The author also designed the research workflow:
  - written task specifications;
  - formal statements frozen and hashed before their proofs;
  - review of every stage by a second AI system;
  - machine verification.
- **AI coding agents** produced the derivations, proofs, Lean formalization and numerical experiments. This was mainly OpenAI's Codex, with review and revisions by Anthropic's Claude.

Every theorem stated as verified is checked in Lean 4 against the three axioms above. The author reproduced the complete verification from a clean clone.

The author has not yet worked through every proof line by line. The correctness of the verified statements rests on the formal verification; the informal exposition may contain imprecisions.

## License

- Code (`lean/`, `numerics/`, `verify.sh`): Apache License 2.0, see [`LICENSE`](LICENSE).
- Paper (`paper/`): Creative Commons Attribution 4.0 International, see [`LICENSE-paper.md`](LICENSE-paper.md).

Copyright 2026 Yizhe Ding.

## Citation

Archived on Zenodo:

- Version 1.0: [doi:10.5281/zenodo.24842345](https://doi.org/10.5281/zenodo.24842345)
- All versions (always resolves to the latest): [doi:10.5281/zenodo.24842344](https://doi.org/10.5281/zenodo.24842344)

See also [`CITATION.cff`](CITATION.cff).
