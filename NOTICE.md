# Attribution, licensing and document history

**Nathan Durfee is the project curator.** This credit describes curation
only. No human scientific authorship, affiliation or ownership of the
mathematics is claimed.

AI systems developed the mathematical arguments, Lean formalization,
software and writeups. They also carried out a separate internal review
and produced the step-prime supplement and its verification program.
The Lean kernel checks the formal statements. Human peer review and an
independent external comparison of those statements with the intended
mathematical claims remain outstanding. Novelty and priority are unverified.

## License scope

The following grants apply only to rights that can be licensed by the
respective rights holders. They do not restrict the use of mathematical
facts, public-domain material or material otherwise free to use.

- **Original Lean code** — The [MIT License](LICENSES/MIT.txt) applies
  to independently created original code in the `.lean` files in the
  repository root, `Detectors/` and `examples/`. Retain the copyright
  and permission notices as the license requires.
- **Original writeups** — Eligible original writing in `README.md`,
  this notice, `docs/*.md` and the manuscript, supplement and review
  in `paper/` (LaTeX and PDF) is licensed under
  [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
  where rights permit. The [license text](LICENSES/CC-BY-4.0.txt)
  is included. Give appropriate attribution, keep applicable notices,
  link the license and indicate changes. Do not imply endorsement.
- **Other files** — These grants do not separately license Python or shell
  scripts, the CI template, build configuration or generated verification
  records. Material quoted or reproduced in another file retains its
  applicable terms.
- **Third-party material** — Existing licenses, notices and credits
  continue to apply to upstream code, third-party text, fonts and other
  third-party material. The project grants do not relicense them.

When reusing the writing, the following credit can be adapted to identify
the specific title, revision and any changes.

> *[Divisibility of prime-detecting coefficients](https://github.com/AstroCat93/progression-divisibility-lean)*.
> Project curator Nathan Durfee. Mathematics, formalization and writing
> developed by AI systems. Eligible original writing licensed under
> [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The license texts come from the [SPDX License List data](https://github.com/spdx/license-list-data/tree/67703f3a37fea2bb626dd88c4ac8adb7f8113209/text).
The MIT notice refers to the respective rights holders without assigning
ownership to the project curator.

## Preserved review documents

The [manuscript](paper/Divisibility-on-arithmetic-progressions.pdf) and
[step-prime supplement](paper/Step-prime-supplement.pdf) are preserved
pre-formalization review versions. The [three-page overview](paper/Divisibility-Lean4-review.pdf)
records the subsequent Lean verification. All three PDFs and their LaTeX
sources retain their original bytes. Historical references to private
review, publication, permissions and verification describe their status
when drafted. For current project terms use this notice. For the exact
formal scope see the [statement map](docs/Results.md) and
[verification record](docs/Verification.md).

The manuscript contains the full bibliography. Separate historical
computation archives and review correspondence are outside this tree.

## Mathematical and software sources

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

## Fonts in the preserved PDFs

The PDFs embed subsets of Latin Modern and Latin Modern Math (GUST Font
License), Lato (Łukasz Dziedzic, SIL Open Font License) and MSBM10
(American Mathematical Society, SIL Open Font License). Their original
terms and reserved font names remain in effect. No standalone font
files are distributed here.
