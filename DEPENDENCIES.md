# Dependencies

The toolchain is `leanprover/lean4:v4.35.0`. Mathlib is fixed at
`56a005855ea17e0b0958f73ec801ae140b0a1679`. All public transitive
revisions are recorded in [the lockfile](lake-manifest.json) and
[the source manifest](verification/source.json).

Two companion libraries are supplied as source packages.

| Package | Directory | Mathematical content |
| --- | --- | --- |
| `detStructures` | [vendor/DetStructures](vendor/DetStructures) | Countable determinant ensembles, uniformization, birth paths, Gibbs kernels and finite Eynard–Mehta identities. |
| `kmPolynomials` | [vendor/KM](vendor/KM) | Karlin–McGregor polynomial and graphical machinery, multivariate determinant quotients, positive torus bases and factorization extremality. |

Both retain their original `DetStructures` and `KM` namespaces and import
paths. KM uses the supplied DetStructures package. The three manifests
use identical public dependency revisions. Companion sources are included
in full under their mathematical module roots, including transitive
inputs. Their package requirements resolve locally. Standard public
packages are fetched at the exact revisions in the lockfiles.

The project uses TOML Lake configuration. `ComparatorChecks` has source
root `comparators`, preserving its logical module names. The ordinary
default target is `InhomogeneousModels`. The additional production modules
`InhomogeneousModels.BlockToeplitzRHPNorm` and
`InhomogeneousModels.BridgeRHPCauchyGluing` are explicit verification targets.

Python 3.11 or newer runs the source checks. Linux, Bubblewrap, Git,
coreutils and util-linux are needed for Comparator. The pinned Lean
installation supplies `lake comparator`, the exporter and the bundled
kernel checkers. See [verification instructions](VERIFICATION.md).
