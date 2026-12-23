# Reproduction and troubleshooting

## Fresh checkout

Use a machine with Git, [elan](https://github.com/leanprover/elan), Python 3.9+ and enough space for Mathlib, PDEAtlas and Lean build artifacts. Commands use a POSIX shell. The first run requires network access to the dependency repositories and Lean distributions. No cluster account is needed.

For a reproducible run, use the full commit hash of the release you are checking. From a Git checkout containing that commit, the following creates a separate, empty build tree next to the checkout.

```sh
rev=$(git rev-parse HEAD)
git worktree add --detach ../EASLean-clean "$rev"
cd ../EASLean-clean
git rev-parse HEAD
git status --short
```

## Source ZIP or audit package

The outer audit package contains the source ZIP and its checksum file. Extract the outer package first, then open a shell in the directory containing `EASLean.zip` and `EASLean.zip.sha256`. For a standalone download, save those two release assets together. Run the following in a fresh directory.

```sh
shasum -a 256 -c EASLean.zip.sha256
python3 -m zipfile -e EASLean.zip .
cd EASLean
test -f lakefile.toml && test -f scripts/verify.py
```

On Linux, `sha256sum -c EASLean.zip.sha256` also works. If the source ZIP has already been extracted, enter its EASLean directory once. The ZIP alone contains no Git history. The audit package supplies the raw Git commit objects for independent tree comparisons. Compare the full commit ID against a trusted reference before relying on its provenance.

The verifier reads Lean sources and logs explicitly as UTF-8. If an external tool requires a UTF-8 locale, choose an installed UTF-8 locale or set `PYTHONUTF8=1` for Python.

## Build and verify

Start in a new shell without a custom Lean search path. Keep the checked-in manifest. Running `lake update` may change the dependency graph.

```sh
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
elan toolchain install "$(cat lean-toolchain)"
python3 scripts/verify.py --sources-only
lake env lean --version
lake exe cache get
python3 scripts/verify.py
```

Expect Lean 4.36.0. Lake materializes the pinned dependencies under `.lake/packages`. The cache command fetches Mathlib artifacts. To build without the Mathlib cache, omit that command and allow substantial extra time. For a build from source without Lake build-cache downloads, also run `lake --no-cache build` before verification. An empty checkout removes any dependence on previous EAS artifacts.

The verifier uses the Python standard library. It checks the source inventory and SHA-256 digests, runs the three default Lake targets, and requires a nonempty `.olean` for every listed module under `.lake/build/lib/lean`. Then it elaborates the audit files again. A successful run ends with these lines.

```text
Joint/Full436.lean passed 76 axiom checks.
Verification passed.
```

The two query lists contain 2,026 and 76 entries respectively. The verifier compares names and multiplicities and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It rejects missing reports, `sorryAx` and declaration-use diagnostics in those logs. The checks concern the queried declarations and their dependencies. They do not establish that the statements express every intended mathematical claim. The checksum list detects changes relative to this snapshot and is not a signature.

## Diagnose an interrupted run

Run the same verifier again in the same directory to reuse completed jobs. On memory-constrained machines try `export LEAN_NUM_THREADS=2` first. Preserve the first Lean error when reporting a failure. The following commands isolate the stages.

```sh
lake build EAS
lake build EASD
lake build Full436
lake build +EAS.DensityUniform
lake env lean -DwarningAsError=true EASD/Audit.lean
lake env lean -R Joint Joint/Full436.lean
```

EASD treats Lean warnings as errors. The other targets can emit linter or deprecation warnings. Joint files are top-level modules with source directory `Joint`, so their imports use names such as `Joint436`. The default build includes DensityUniform even though the EAS umbrella file does not import it.

The verifier writes `.lake/verification/Audit.log` and `.lake/verification/Full436.log`. To keep the complete console output and the exit status, use the following in Bash.

```bash
set -o pipefail
python3 scripts/verify.py 2>&1 | tee build.log
```

For a reproducibility report, record the Git hash or ZIP digest, operating system, output of `lake env lean --version`, build exit status and both audit logs. If a source digest fails, inspect the differences before changing any files. Use a new worktree to reproduce the frozen revision.
