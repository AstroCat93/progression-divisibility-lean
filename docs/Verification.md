# Reproduce the checks

This is a source distribution. A fresh build needs the official Lean toolchain
and the pinned upstream packages. The release contains no compiled Lean files.
The bundled transcripts and the independent Python checks can be inspected
offline. To rerun Lean offline, provision the toolchain and dependency
cache first.

## Environment and commands

The local verification ran on Linux x86-64 with Lean 4.19.0, Lake 5.0.0,
Git 2.56.1 and Python 3.12.16. The Python programs use only the standard library.
They require Python 3.10 or newer. The optional document build uses pdfLaTeX
and XeLaTeX with Latin Modern and, where available, Lato.

From the unmodified directory containing `lakefile.toml`, verify the manifest.

```sh
sha256sum -c SHA256SUMS
```

Use a compatible official [elan installation](https://github.com/leanprover/elan)
or put the matching official release's bin directory first on PATH.
The project uses [lean-toolchain](../lean-toolchain), [lakefile.toml](../lakefile.toml)
and [lake-manifest.json](../lake-manifest.json). The exact mathlib revision is
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. Eight more Git revisions are
locked in the manifest. Keep that manifest for reproduction. Running an
update can change the dependency graph. See [upstream.txt](../verification/upstream.txt).

```sh
export LEAN_NUM_THREADS=3
lean --version
lake --version
sh scripts/cache.sh
sh scripts/verify.sh
lake env lean --run KernelReplay.lean
lake env lean Review.lean
lake env lean -DwarningAsError=true examples/ReadTheorems.lean
python3 -I -B scripts/index.py
python3 -I -B scripts/audit.py --all
```

- `cache.sh` requests the transitive closure of the 18 direct mathlib imports.
  In the prepared environment the mathlib cache tool found all 3,056
  requested files locally. Network access is normally needed for a new checkout.
- `verify.sh` starts with `lake build`, runs the source and dependency audit
  and executes `lake env lean --run Main.lean examples`. The default target
  imports the complete proof tree. The project does not require any of the
  historical numerical certificates to elaborate a theorem. The bundled
  clean-build transcript predates a help-text edit directing invalid requests
  to `sh scripts/gcd.sh`. The calculator was retested after that edit.
- `KernelReplay.lean` is separate from the proof build. It uses Lean 4.19's
  [module reader and kernel replay](../KernelReplay.lean) to replay the compiled
  mathematical declarations, including auxiliary declarations. Its initial
  kernel environment imports only the upstream modules.
- `Review.lean` prints 101 selected statements. The [correspondence guide](Results.md)
  identifies the paper statements, formulas and alternative proof paths.
  The [linked index](Theorems.md) connects these signatures to their source
  lines and to the full axiom inventory. Run `python3 -I -B scripts/index.py`
  to check that the index agrees with the stored transcripts and source.
- [ReadTheorems.lean](../examples/ReadTheorems.lean) elaborates five
  anonymous examples as a client of the built library. Success is silent.
  These downstream checks are separate from the library declaration counts
  and the compiled library replay. They expose the elementary quantifiers
  behind four general statements and check a finite table by kernel reduction.
- `scripts/audit.py --all` runs `lake env lean Audit.lean` and checks the
  individual dependencies of every named source theorem. It can take much
  longer than the build because the transitive dependency traversal is repeated
  for each name. `--emit` regenerates the file after changes to declaration
  names. It is unnecessary for an unmodified checkout.

### Calculator

```sh
sh scripts/gcd.sh 6 16 7
sh scripts/gcd.sh all 16 -9
sh scripts/gcd.sh examples
python3 -I -B scripts/check_cli.py
```

The wrapper supplies the option separator before the Lean source filename.
On the tested Linux toolchain, omitting this separator can cause a negative
argument to be taken as a Lean flag. The exact direct form for the signed
example is `lake env lean --run -- Main.lean all 16 -9`.

`productG_spec` and `productJoint_spec` prove the factored calculation gives
the gcd on any tail. [Requests](../Detectors/Requests.lean) · `evaluate_iff`
checks the weight string against the allowed domain and the mathematical
output for a numeric step and signed shift. [DemoChecks](../Detectors/DemoChecks.lean)
· `examples_correct` proves each row in the **actual** list of 50 successful
examples, using bounds and witnesses independent of evaluating those rows.
The test also checks five invalid requests in memory. The shell test invokes
six valid and seven invalid commands in separate processes, including a
negative shift, zero and negative steps, malformed labels and missing input.

The OS shell, Lean's standard command-line parsing of the step and shift,
the compiler, interpreter, operating system and terminal are outside the
mathematical proofs. Exact integer arithmetic can require substantial time
and memory. The reference functions `exactG` and `exactJoint` are slower than
the default product evaluation. Generator search, factorization and the
enumeration of potential square roots can dominate on large inputs.

## What the checks establish

Separate clean project directories were used. The proof build started
without a project build directory or project object files. It reused existing
checkouts and cached mathlib objects for the locked upstream revisions.
No rebuild of Lean or mathlib from source, independent compiler implementation
or execution on a hosted CI runner is claimed.

| Check | Included evidence | Meaning |
| --- | --- | --- |
| Final clean build | [entrypoint.txt](../verification/entrypoint.txt) | 108 proof modules plus their root, 889 named public theorems and 50 successful calculator tests. |
| Shared axiom traversal | [QuickAudit.lean](../QuickAudit.lean) | 1,075 theorem constants in the namespace, including generated auxiliaries. A single shared traversal is followed by 40 direct reports. |
| All named theorems | [axioms.txt](../verification/axioms.txt) | Individual `#print axioms` output cross-checked against the source inventory. |
| Replay | [kernel.txt](../verification/kernel.txt) | 2,163 distinct logical declarations, all 889 named theorems present. |
| Statement review | [statements.txt](../verification/statements.txt) | 101 representative signatures printed by Lean. |
| Downstream use | [consumer.txt](../verification/consumer.txt) | Five examples passed and three deliberate alterations failed to elaborate as expected. |
| Help-text retest | [retest.txt](../verification/retest.txt) | The post-edit entry-point results agree with the clean build. |
| Process behavior | [cli.txt](../verification/cli.txt) | 13 commands with expected output and exit status. |

The deliberate changes test whether the example proofs are sensitive to
altered claims. Two diagnostics reject the supplied proof of the altered
statement. Only the finite reduction directly proves a statement false.

The different inventory counts overlap. The [proof index](Theorems.md)
includes source line numbers for the selected results. The replay includes definitions,
inductive types, constructors and generated proofs. It uses the kernel
environment returned from each module to check the next in dependency order.
The elaborator index is rebuilt for each module so that private helper
names from different modules remain distinct. An identical equation theorem for `Detector.eta` appears
in two modules. Its signature and value are compared and it is replayed once.

The compiler also emitted 748 symbols outside the logical replay set.
Lean's standard replay excludes unsafe and partial runtime artifacts. The driver
omits unsafe symbols and generated recursion implementations ending in
`._unsafe_rec`. It rejects other partial declarations and any project postulate
in the logical set. None of the omitted symbols is installed in the checking
environment. Every replayed declaration's type and universe parameters are
checked against the stored signature. Lean collects dependencies from that
kernel map. The only foundational axioms in the union are propositional
extensionality (`propext`), classical choice (`Classical.choice`) and quotient
soundness (`Quot.sound`). Of the 889 named source theorems, 811 use all
three, 45 use only `propext` and `Quot.sound`, 30 use only `propext` and
three use no axioms. No project axiom, proof hole or native-decision
shortcut is used. Finite reductions with `decide` and `decide +kernel` are
part of the Lean proofs.

## Independent numerical checks

```sh
python3 -I -B scripts/check_examples.py
python3 -I -B scripts/step_prime_check.py
```

The first command runs the real CLI self-test, reads its printed rows and
recomputes upper bounds from the factor-pair and signed divisor-sum formulas.
For a completely offline numerical recheck with only Python use

```sh
python3 -I -B scripts/check_examples.py verification/entrypoint.txt
```

The [finite check](../verification/finite.txt) recomputes 4,124 distinct
index and weight pairs. Seven of the 50 rows give excess gcds on their first
five positive inputs. Two still do so after 64 inputs. The additional witnesses
specified for weights 40 and 54 reduce those to 243 and 625. Rows labeled
`all` use five weights for a divisibility upper bound. A finite sample cannot
supply the lower bound over the entire tail. That implication comes from the
proved mathematics. The script also checks all 12 cells in the numerical
table on the first page of the [review](../paper/Divisibility-Lean4-review.pdf).

The separate [step-prime check](../verification/step-prime-check.txt) reproduces
the supplement's 42,594 triples, of which 42,178 have step below 208. It
finds the same two exceptions. The 649 dyadic cases and 23,616 probes at 3
are separate diagnostic counts. These checks do not substitute for the
universally quantified Lean theorems.

## Documents and CI

The document sources are self-contained. Run `sh scripts/build_papers.sh`
with the TeX tools installed. It writes to `build/papers/`, leaving the
historical copies intact. The local TeX Live installation needed previously
created format files and font maps on its search path. Both historical
documents matched the originals after extracting text and normalizing
whitespace. PDF metadata and available fonts can affect byte identity.

The standalone review PDF is also provided inside the source archive.
The root checksums describe the original files in this distribution.
The Git attributes file requests LF line endings for text and binary
handling for PDFs. Regenerate the checksums if a later release changes files.
PDF services may rewrite the internal encoding of a separately served copy.

The [workflow template](../ci/lean.yml.example) is inactive. To opt in after
review and authorization, place it at `.github/workflows/lean.yml` in the
approved repository. It declares only a manual dispatch with read-only content
permission. It pins the checkout action by commit and checks the official
Linux release archive against the recorded SHA-256. The longer full inventory
is optional there. Its YAML and shell syntax were checked locally. No GitHub
workflow was dispatched. Review the availability and price of runner minutes
before use.
