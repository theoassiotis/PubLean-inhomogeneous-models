# Verification

The source inventory and executable Lean token contracts can be checked
without compiling the library.

```sh
python3 verification/check.py
```

The inventory hashes every payload file except its own checksum file.
`lean-sources.json` records every supplied mathematical Lean source,
including companions and comparator declarations. `statements.json`
records the complete signatures of all 25 comparison declarations.
`source.json` records the paper, toolchain and public dependency revisions.
The checker validates hashes, dependency paths, import availability,
isolated challenge placeholders and documentation links.

A full library and statement check is available as follows.

```sh
scripts/verify.sh
```

It builds the production library, both additional production targets and
the complete solutions, then elaborates `verification/Check.lean` with
trust zero and checks the transitive axiom reports. The permitted axioms
are `propext`, `Classical.choice` and `Quot.sound`. Mathematical conditions
on models, rates, weights and contours appear explicitly in the statements
and the correspondence table.

The comparator suites run through the pinned toolchain's native command.

```sh
scripts/verify-comparator.sh
```

The optional argument `principal` or `matrix` selects one suite. Each
suite builds and exports its challenge and solution under Bubblewrap,
compares all listed theorem statements and their referenced definitions,
checks permitted axioms, and invokes the bundled kernels with `--paranoid`.
CPU affinity is bounded to four eligible CPUs. Linux namespaces must be
available to Bubblewrap. The launcher supplies an additional private
runtime mount on systems lacking the sandbox's user mountpoint. It
preserves the real sandbox and the empty network namespace during builds,
exports and kernel checks.

Challenge placeholders occur only in
`comparators/ComparatorChecks/Challenge.lean` and its matrix companion.
The solutions are complete and do not import either challenge. Their
trusted imports include the model definitions and some accompanying
proved results, as documented in [CORRESPONDENCE.md](CORRESPONDENCE.md).
The ordinary build has the production root as its default target.

Logs from new runs are written below `.lake/release-verification`.
[VERIFICATION_REPORT.md](VERIFICATION_REPORT.md) distinguishes the
historical mathematical checks from the source checks for this distribution.
