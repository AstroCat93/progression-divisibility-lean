# Provenance, attribution and private release review

**No public license or publication permission has been granted for this project.**
The tree is prepared for review. No repository was created on GitHub.
No submission, public issue, correspondence or release is part of this build.

## Work in this tree

The mathematical arguments, formalization, commentary and code were developed
with extensive AI assistance. AI systems also performed a separate internal
review, developed the step-prime supplement and generated verification programs.
This is neither an external referee decision nor evidence of priority.
No human author, affiliation or copyright owner has been assigned by the
packager. The paper files and the supplemental Python certificate retain
their original content. Their SHA-256 digests are included in the root manifest.

The original texts refer to their verification status at the time of drafting.
The present proof record supersedes that status for the specified Lean
statements. The manuscript's separate historical computation archive and
review correspondence are outside this distribution. The full bibliography
is in the manuscript.

- Craig, van Ittersum and Ono, [Integer partitions detect the primes](https://doi.org/10.1073/pnas.2409417121),
  introduce the distinguished forms. See also [arXiv v2](https://arxiv.org/abs/2405.06451v2).
- Chrobak and Craig, [Universal Ramanujan-type congruences for prime-detecting quasimodular forms](https://arxiv.org/abs/2608.18892v1),
  supply the displayed positive-index notation, existence results and the
  motivating questions. References to Conjecture 6.1 concern that version.
- Craig and Merca, [On Ramanujan-type congruences for multiplicative functions](https://arxiv.org/abs/2112.05649v2),
  give context for separating the fixed and varying factors of a progression.
- The [Lean](https://lean-lang.org/) and [mathlib](https://leanprover-community.github.io/)
  communities supply the prover and libraries, including Dirichlet's theorem
  in `Mathlib.NumberTheory.LSeries.PrimesInAP` and lifting and order results.
  The replay driver calls Lean's built-in
  [Environment.replay](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Replay.lean).

## External packages

No Lean binary, mathlib source tree, compiler output, dependency cache
or third-party action implementation is included. The following top-level
licensing files were checked at the listed revisions. Package-specific notices
and bundled components may add requirements. Review the full upstream files
if any part is redistributed. This is a technical inventory, with no legal
opinion about rights in the new work.

| Dependency | Pin | Upstream license |
| --- | --- | --- |
| Lean and Lake | [v4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) | [Apache-2.0](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE) and the binary distribution's LICENSES file |
| mathlib | [`c44e0c8ee63ca166450922a373c7409c5d26b00b`](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| plausible | [`77e08eddc486491d7b9e470926b3dbe50319451a`](https://github.com/leanprover-community/plausible/tree/77e08eddc486491d7b9e470926b3dbe50319451a) | [Apache-2.0](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| LeanSearchClient | [`25078369972d295301f5a1e53c3e5850cf6d9d4c`](https://github.com/leanprover-community/LeanSearchClient/tree/25078369972d295301f5a1e53c3e5850cf6d9d4c) | [Apache-2.0](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| importGraph | [`e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b`](https://github.com/leanprover-community/import-graph/tree/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b) | [Apache-2.0](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| proofwidgets | [`c4919189477c3221e6a204008998b0d724f49904`](https://github.com/leanprover-community/ProofWidgets4/tree/c4919189477c3221e6a204008998b0d724f49904) | [Apache-2.0](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| aesop | [`5d50b08dedd7d69b3d9b3176e0d58a23af228884`](https://github.com/leanprover-community/aesop/tree/5d50b08dedd7d69b3d9b3176e0d58a23af228884) | [Apache-2.0](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| Qq | [`fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02`](https://github.com/leanprover-community/quote4/tree/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02) | [Apache-2.0](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |
| batteries | [`f5d04a9c4973d401c8c92500711518f7c656f034`](https://github.com/leanprover-community/batteries/tree/f5d04a9c4973d401c8c92500711518f7c656f034) | [Apache-2.0](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | [`02dbd02bc00ec4916e99b04b2245b30200e200d0`](https://github.com/leanprover/lean4-cli/tree/02dbd02bc00ec4916e99b04b2245b30200e200d0) | [MIT](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |
| Optional actions/checkout | [`11bd71901bbe5b1630ceea73d27597364c9af683`](https://github.com/actions/checkout/commit/11bd71901bbe5b1630ceea73d27597364c9af683) | [MIT](https://github.com/actions/checkout/blob/11bd71901bbe5b1630ceea73d27597364c9af683/LICENSE) |

The locked source revisions are in [lake-manifest.json](lake-manifest.json).
The license hashes for the local toolchain and dependency checkouts are in
[verification/upstream.txt](verification/upstream.txt).

## Decisions before any release

1. Have a human number theorist check the statement map against the original
   references. Revisit the literature and the treatment of the displayed family
   separately from broader detector classes.
2. Decide who will take responsibility for the mathematics, software and any
   AI-use disclosures. Reconcile historical wording and private labels in
   a separately versioned paper if release is approved.
3. Confirm rights to the text, supplement, code and embedded fonts. Choose
   explicit terms separately for software and documents if appropriate.
   Upstream licenses do not assign a license to these new files.
4. Review the archive and CI template, confirm compute limits and obtain
   an explicit release decision before any public push or run on a paid service.
