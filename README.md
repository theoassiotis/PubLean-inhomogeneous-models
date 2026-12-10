# Integrable models in inhomogeneous space

A Lean formalisation of the principal results of
[On some integrable models in inhomogeneous space,
arXiv:2310.18055v2](https://arxiv.org/abs/2310.18055v2).

The library proves determinantal laws for packed inhomogeneous interlacing
particle systems, conditioned independent walks, arbitrary-start edge
projections, extreme coherent graph probabilities, height duality, weighted
Aztec shuffling, and scalar nonintersecting bridge limits. It also proves the
finite matrix bridge correlation formula with a circular Riemann–Hilbert
representation for every positive block size.

| Results | Main declarations |
|---|---|
| Packed mixed correlations and row histories, 2.9 and 2.14 | `theorem29`, `theorem214` |
| Discrete Bessel limit, 2.20 | `theorem220`, `discreteBesselLaw_unique` |
| Level-dependent laws and conditioning, 2.24 and 2.28 | `theorem224`, `theorem228` |
| Arbitrary-start edges and signed arrays, 2.32 and 9.5–9.6 | `theorem232`, `theorem95`, `theorem96` |
| Extreme coherent probabilities, 2.37 | `theorem237` |
| Height involution, all-times stability and duality, 2.40, 2.43–2.44 | `HeightDuality.height_involutive`, `HeightDuality.proposition243Birth`, `HeightDuality.proposition243Bernoulli`, `HeightDuality.proposition243Geometric`, `theorem244` |
| Coupled weighted Aztec covers, 2.48 | `theorem248` |
| Scalar bridge bottom-path limits, 2.50 | `theorem250` |
| Finite matrix bridge and circular RHP, 13.4 | `BlockToeplitzBridge.source_correlations`, `BlockToeplitzRHP.exists_circleRHPSolution_unique`, `BlockToeplitzRHP.reproducingKernel_eq_rhp` |

Declarations are in the `InhomogeneousModels` namespace. The main import is
[InhomogeneousModels.lean](InhomogeneousModels.lean).
[CORRESPONDENCE.md](CORRESPONDENCE.md) gives the complete paper-to-Lean map,
mathematical conventions, restrictions and omissions.
[CORRECTIONS.md](CORRECTIONS.md) records the corrected printed formulas.
In particular, the Bessel inclusion tests use distinct sites, Theorem 2.50
has at least one interior observation time, and the matrix RHP is circular.
General matrix asymptotics are outside the claimed results.

## Build

Install [Lean using elan](https://github.com/leanprover/elan).
The project uses `leanprover/lean4:v4.35.0`; Mathlib and the other public
dependencies are fixed by `lake-manifest.json`. The required KM and
DetStructures source libraries are included under `vendor` as local Lake
dependencies. See [DEPENDENCIES.md](DEPENDENCIES.md).

```sh
lake exe cache get
lake build
```

## Verify

```sh
bash scripts/verify.sh
bash scripts/verify-comparator.sh
```

The comparator covers 24 principal and supporting declarations and one
finite matrix declaration. Its two challenge files contain intentional
theorem placeholders outside the ordinary library build; the matching
solutions provide their proofs. [VERIFICATION.md](VERIFICATION.md)
describes the checks and their requirements, including the lean4lean kernel
checker. [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md) records the
available verification evidence.

## Licence

This project is licensed under the [Apache License 2.0](LICENSE).
Included third-party source retains its applicable licences and notices;
see [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).

[Citation](CITATION.cff) · [Mathematical references](REFERENCES.md) · [Third-party notices](THIRD_PARTY_NOTICES.md)
