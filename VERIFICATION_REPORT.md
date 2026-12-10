# Verification report

## Source distribution checks

The source-integrity checks compare executable Lean tokens against the
mathematical source and fixed companion inputs. Comment changes preserve
those tokens. The package contains all companion mathematical source
modules and resolves their package requirements locally. Public
requirements retain their exact revisions.

The following checks were completed on this source distribution.

- Executable token identity for all supplied mathematical and comparator
  Lean files against their source inputs.
- Complete file inventory and SHA-256 checksums.
- Availability of all project and companion imports and consistency of
  the three Lake manifests and TOML package paths.
- Exact challenge signature contracts, complete solution source, and
  isolation of the 25 intentional theorem placeholders.
- Documentation links, script syntax, and exclusion of repository metadata,
  caches, workflow files and development material.

The initial source-distribution checks established lexical agreement.
The clean compilation and interface checks of the packaged layout are
recorded below.

## Historical mathematical verification

The evidence records the mathematical source before redistribution.
The original Lean version is 4.35.0, compiler commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with the public revisions
listed in [verification/source.json](verification/source.json).
The original combined dependency arrangement used the same companion
sources now supplied locally. The Lean module names are preserved.

| Historical check | Recorded result | Scope |
| --- | --- | --- |
| Production build | Exit 0, 4,595 jobs | Root library and two additional production modules. |
| Principal Comparator | Exit 0 | 24 declarations with the exact signatures in the principal configuration. |
| Circular matrix Comparator | Exit 0 | The combined finite bridge, corrected formula and circular Riemann–Hilbert statement. |
| Six kernels, both suites | Accepted | Lean default, Lean paranoid, lean4lean, Nanoda, con-leche and con-ron checked the solution exports. |
| Principal axiom consumer | Permitted axioms only | Ten Section 2 theorem exports and Theorems 9.5–9.6. |
| Full production native replay | Exit 0 | All 459 production modules in the recorded source inventory. |

The distribution preserves the executable content of these mathematical
sources and the JSON comparator configurations. The `comparators` source
root and vendored package paths change the build arrangement. The new
compilation checks below cover this arrangement. The historical Comparator
and independent-kernel runs have not been repeated for the relocated packages.

[Historical comparator logs](verification/evidence/comparator-principal.log) ·
[Matrix log](verification/evidence/comparator-matrix.log) ·
[Build receipt](verification/evidence/ordinary-build.log) ·
[Axiom output](verification/evidence/principal-axioms.txt) ·
[Native replay](verification/evidence/native-replay.txt)

## Evidence and qualifications

The included evidence copies retain export target names, verdicts,
intentional challenge warnings and recorded exit statuses. They are
excerpts of the original records. Workspace-path lines and source-control
metadata are excluded. SHA-256 values of the original records and the
published copies are provided in
[verification/evidence/provenance.json](verification/evidence/provenance.json).
No checker binaries or prebuilt proof artifacts are distributed.

Earlier unsuccessful sandbox launches reported a read-only uid-map or
a missing user runtime mountpoint. A successful launch then used the real
Bubblewrap sandbox with a private runtime mount. Initial project runs
stopped at missing imports or explicit proof arguments before a comparison
verdict. Those errors were repaired before the successful recorded runs.
The successful receipts cover the corrected files.

The historical statement comparison uses the mathematical corrections and
scope in [CORRECTIONS.md](CORRECTIONS.md). General nested Bessel contours,
general-contour matrix Riemann–Hilbert problems and the general matrix
asymptotic theorem remain outside the completed claims. Foundational
axiom checks and kernel acceptance establish the formal statements and
proofs. The correspondence document identifies their mathematical objects
and explicit hypotheses.

## Clean source build — 10 December 2026

The tested release source commit is
`56ef5f990c2d60dd10ae9ef5a93ac06094968529`. A fresh isolated Linux
checkout of this commit started with no project or bundled companion build
outputs. Lean 4.35.0 was obtained from the official release. All nine public
Git dependencies matched the lockfile, and the two companion packages
resolved to `vendor/DetStructures` and `vendor/KM`. Every explicit Lean
search path was inside that checkout or the pinned standard toolchain.

The documented cache command first encountered an unwritable default
cache directory. With a writable cache directory, the cache endpoint
returned HTTP 403 through the network policy. That download was stopped
with exit 143. The dependencies were then compiled from their pinned
public source, with CPU affinity limited to four cores.

| Command | Result | Scope |
| --- | --- | --- |
| `lake --no-ansi --no-cache build InhomogeneousModels InhomogeneousModels.BlockToeplitzRHPNorm InhomogeneousModels.BridgeRHPCauchyGluing` | Exit 0, 4,595 jobs, 4,445.79 seconds | All 459 production modules freshly compiled, together with their imported bundled and public dependencies. |
| `lake --no-ansi --no-cache build ComparatorChecks.Solution ComparatorChecks.Matrix.Solution` | Exit 0, 17.55 seconds | Both complete solution modules and their shared definitions compiled. |
| `lake env lean --trust=0 -DautoImplicit=false verification/Check.lean` | Exit 0, 3.54 seconds | Principal theorem applications and the 25 comparison declarations elaborated. |
| Axiom-log policy check | Exit 0 | All 25 comparison declarations reported only permitted axioms. |

The axiom output contains only `propext`, `Classical.choice` and
`Quot.sound`. Source and statement contracts retain the mathematical
content of the source distribution. Mathematical source, proofs,
namespaces, imports, dependency revisions, toolchain and Lake settings
retain their source-commit identities.
The additional packaging change is an ignore rule for build directories
inside the bundled packages. The inventory hashes were refreshed for this
report, that ignore rule and the new evidence.

This run compiled the documented production targets and the dependencies
they import. It does not claim a build of every unused companion module.
The historical Comparator and kernel evidence above is retained unchanged.
No new Comparator, proof-export or independent-kernel run was performed.
Compilation does not independently establish correspondence with the paper.
The stated corrections and scope qualifications continue to apply.

[Source-bound receipt](verification/evidence/clean-build.json) ·
[Production module coverage](verification/evidence/clean-build-production-modules.txt) ·
[Production build excerpt](verification/evidence/clean-build-production-build.log) ·
[Solution build excerpt](verification/evidence/clean-build-solution-build.log) ·
[Statement and axiom output](verification/evidence/clean-build-statement-axioms.txt) ·
[Resolved search paths](verification/evidence/clean-build-search-path.txt)
