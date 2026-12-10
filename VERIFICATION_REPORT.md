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

A clean build of the packaged layout and compiled checks of its new
entry points have not been performed. The source-preservation checks
establish lexical agreement of executable content, rather than a new
compiled verification of the relocated packages.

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
root and vendored package paths change the build arrangement. Historical
acceptance has not been rerun for this arrangement. The verification
scripts provide the corresponding checks for a new build.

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
