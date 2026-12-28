# Euler–alignment in Lean 4

Formalization of *Finite-Time Breakdown for the Multidimensional Euler–Alignment System with Weakly Singular Kernels*.

The system is posed on ℝⁿ with kernel $|x|^{-\sigma}$ for **0 < σ < n**. The local theory allows vacuum and bounded velocities outside L². Under the symmetry, transverse sign and strict compression hypotheses, the classical solution has finite lifespan.

## Start with the statements

Open [Joint436.lean](Joint/Joint436.lean) for the connection between the compact-interval estimate and the constructed maximal solution. The following declarations are in the namespace `EAS.Mild`.

| Declaration | What to look for |
| --- | --- |
| [interior_local_to_maximal](Joint/Joint436.lean) | Uniform local existence, uniqueness on overlaps and continuation |
| [pointwise_singularity](Joint/Joint436.lean) | Lifespan bound, divergence of the gradient integral, velocity maximum principle and endpoint gradient unboundedness |
| [gaussian_general_breakdown](Joint/GaussianBridge.lean) | Every positive transverse coefficient vector and every λ above the explicit threshold |
| [raw_inhomogeneous_local](Joint/BaseData.lean) | Additional velocity regularity for 2σ > n with initial L² data |

The [A–E guide](docs/ARTICLE.md) explains the hypotheses, data encoding and supporting results. [Full436.lean](Joint/Full436.lean) collects the main imports and 76 axiom queries.

## Reproduce the build

Use a fresh checkout with Git, elan and Python 3.9 or later. For the source ZIP, first enter the extracted project with `cd EASLean`. For a Git checkout, start at the repository root. Check that `lakefile.toml` and `scripts/verify.py` are in the current directory. See the [archive instructions](docs/BUILD.md) for checksum verification.

```sh
elan toolchain install "$(cat lean-toolchain)"
python3 scripts/verify.py --sources-only
lake exe cache get
python3 scripts/verify.py
```

The last command runs `lake build`, checks for 951 compiled modules and rechecks both axiom lists. For compilation alone use `lake build`. A full build can take hours. See [Reproduction and troubleshooting](docs/BUILD.md) for a clean checkout, individual targets, logs and the precise trust checks.

## Source layout

| Directory | Contents |
| --- | --- |
| [EAS](EAS) and [EAS.lean](EAS.lean) | 184 files including the separate DensityUniform target |
| [EASD](EASD) | 723 files for local theory and continuation, including the declaration audit |
| [Joint](Joint) | 44 files connecting the two developments and proving supplementary statements |

This checkout uses **Lean 4.36.0** throughout. The original Lean 4.35 development and the separate PDEAtlas experiment are identified in [Source provenance](docs/PROVENANCE.md). No manuscript, private cluster configuration or compiled libraries are needed.

## Citation and license

To cite the formalization, use Daniel Lear, *EASLean: Euler–alignment in Lean 4*, version 1.0.0. Machine-readable citation metadata is in [CITATION.cff](CITATION.cff). Cite the paper separately when referring to the mathematical results.

The original code and documentation are released under the [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) and [source provenance](docs/PROVENANCE.md) for third-party material, adaptations and tool acknowledgments. The paper is distributed separately.
