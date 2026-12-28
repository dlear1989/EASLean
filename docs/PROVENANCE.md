# Source provenance

This is a unified Lean 4.36.0 checkout. Its Git parent belongs to EASLean. The separate experiment supplied the local theory and joint proofs.

| Input | Revision | Use |
| --- | --- | --- |
| EASLean | `892face5b0aadf4de3154e063f683555bb9f020e` | Historical Lean 4.35.0 development, including DensityUniform |
| Joint experiment | `d185489d591c0a9f8f4d5354dc7fa747bc82e600` | EASD, joint files and eleven Lean 4.36 adaptations under EAS |
| [PDEAtlas](https://github.com/lean-dojo/PDEAtlas/tree/69b65dd04186182aa355898ce14a82f2ba3a8834) | `69b65dd04186182aa355898ce14a82f2ba3a8834` | Pinned Lake dependency named LeanPDE |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | v4.36.0 via the Lake manifest |

The source comparison used the 723 module digests in the experiment's validation record and the 227 digests in its joint record. Top-level joint modules were moved into the source directory `Joint` with their original module names. [SHA256SUMS](../SHA256SUMS) also covers DensityUniform and the three build inputs. Building this checkout does not require either historical working directory.

The development incorporates supplementary Lean proofs from the Open Math OS review, including the Gaussian and origin bridges and the velocity-space supplement. OpenAI Codex assisted with proof development, debugging and preparation of the release. Open Math OS reported a clean build of revision `cea047e394331fdba4f55d0d9a2c4a4b5c825a7c` with 951 artifacts. The Lean files, build inputs and verifier are unchanged in version 1.0.0. Run the [reproduction procedure](BUILD.md) to check this checkout independently.

PDEAtlas is fetched as a dependency. [MixedTemperedDerivative](../EASD/MixedTemperedDerivative.lean) identifies its adaptation of PDEAtlas derivative arguments. See the upstream [license](third-party/PDEAtlas-LICENSE) and [notice](third-party/PDEAtlas-NOTICE), including its exceptions. These notices concern upstream material. The project license applies to original EASLean contributions. See the [project notice](../NOTICE).
