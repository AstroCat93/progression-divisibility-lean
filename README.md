# Divisibility of prime-detecting coefficients

**Lean 4.19.0 · mathlib v4.19.0**

**Project curator** — Nathan Durfee

AI systems developed the mathematical arguments, Lean formalization, software
and writeups and performed a separate internal review. Nathan Durfee is
credited for project curation only. No human scientific authorship is claimed.

**Review status** — Novelty and priority have not been established. Human peer
review and independent external review of how the Lean statements correspond
to the mathematical claims are still outstanding.

[Three-page overview](paper/Divisibility-Lean4-review.pdf) · [Statement map](docs/Results.md) · [Proof index](docs/Theorems.md) · [Reproduction guide](docs/Verification.md)

Given a progression such as 7, 23, 39, 55, …, what is the largest integer
that divides every coefficient in it? Does removing the first million terms
change the answer? Can a few weights tell us the answer for every weight?

Lean checks formal statements for the seven numbered results in the
[manuscript](paper/Divisibility-on-arithmetic-progressions.pdf), the
step-prime rule and the sharpness and counterexample results in the
[supplement](paper/Step-prime-supplement.pdf). The repository includes a
calculator whose outputs are proved equal to the infinite gcds.

The manuscript and supplement are preserved pre-formalization review versions.
The three-page overview records the later Lean verification. All three PDFs
and their LaTeX sources are unchanged. Their review labels and statements
about publication, licensing or proof status reflect the time of drafting.
See the [current terms and attribution](NOTICE.md), [statement map](docs/Results.md)
and [verification notes](docs/Verification.md) for scope and reproduction steps.

## A small example

For an even weight $k$ at least 6, make a number $b_k(n)$ from all ordered
factor pairs $d e=n$. At weight 6, each pair contributes
$d(d^2-1)(e^2-1)/6$. For $n=4$, only the pair $(2,2)$ contributes.
It gives $2\cdot 3\cdot 3/6=3$. For a prime, each pair has a 1 and the
result is zero. Each composite gives a positive result.

The first five inputs are 7, 23, 39, 55 and 71. Only 39 and 55 contribute
positive scores. At weight 8 these are 124,544 and 174,720.

The greatest common divisor at weight 6 on the progression above is **512**.
Allow every even weight from 6 onward and the answer becomes **128**.
Both answers hold after **any** finite initial segment is removed. A finite
sample alone can give a misleading answer. At weight 8 the first five inputs
give 896. Adding the later input 119 brings it down to 128. The proof shows
that even an infinite continuation cannot drive it lower.

There is a sharp shortcut for one part of the calculation. If the step is a
power of a prime $p$, weights 6 and 10 determine exactly how many copies of
$p$ divide the all-weight gcd. At a step with several prime divisors this can fail. For both
shifts 56 and 88 at step 208 the gcds at weights 6, 8 and 10 are 130, 5 and 65.
Weights 6 and 10 suggest the common factor 13. Weight 8 rules it out.
The all-weight gcd is 5. Lean proves that 208 is the **first failing step**
when the output prime must divide the step.

### Why this does not prove twin primes

For $n$ at least 2, primality requires an exact zero. A divisibility test also
accepts positive multiples. The proof of `Detector.composite_pairs` goes further.
For any prescribed positive modulus and starting progression, a refinement
can make **both** $n$ and $n+2$ composite while every displayed coefficient
at both inputs is divisible by that modulus. The refinement can change with the
modulus. This produces no pair of simultaneous zeros and gives no count of
twin primes.

## Run it

Use the pinned toolchain, Git and Python 3.10 or newer. With the official
[elan](https://github.com/leanprover/elan) toolchain manager on your PATH,
run these commands from the directory containing `lakefile.toml`.

```sh
sh scripts/cache.sh
sh scripts/verify.sh
lake env lean --run KernelReplay.lean
```

The first command downloads upstream dependencies. The second builds the
proofs, checks the union of their axiom dependencies, prints individual
reports for 40 results and runs 50 examples. The third replays the compiled
mathematical declarations into a fresh kernel environment with only upstream
imports. A longer per-theorem check is available separately.

```sh
lake env lean Review.lean
python3 -I -B scripts/audit.py --all
```

### Read or use the proofs

[Five standalone examples](examples/ReadTheorems.lean) start from `import Detectors`.
They check the small table above, the signed shift, the two-weight shortcut,
the failure at step 208 and the simultaneous composite-pair construction.
They use divisibility of individual coefficients and explicit quantifiers,
so a reader can compare the conclusions directly with the intended questions.

```sh
lake env lean -DwarningAsError=true examples/ReadTheorems.lean
```

### Calculate a gcd

The arguments are **weight, step, shift**. Use `all` for all even weights at
least 6. The step must be positive. The shift can be signed. The cutoff is
omitted because the answer is independent of it.

```sh
sh scripts/gcd.sh 6 16 7           # 512
sh scripts/gcd.sh all 16 -9        # 128
sh scripts/gcd.sh 6 5040 4007      # 483840
sh scripts/gcd.sh all 5040 4007    # 120960
sh scripts/gcd.sh all 94208 3072   # 1
sh scripts/gcd.sh all 94208 7168   # 23
```

The wrapper runs `lake env lean --run -- Main.lean`. The second double dash
keeps a negative shift from being parsed as a Lean command-line option.

The calculation uses exact integers. Large inputs can be expensive. The
88-entry theorem bounds the number of local list entries per prime and fixed
weight. It places no constant bound on bit complexity or running time.

## Inspect the evidence

- [Original statements and Lean declarations](docs/Results.md)
- [Rebuild and trust boundary](docs/Verification.md)
- [Proof run and examples](verification/entrypoint.txt)
- [Every named theorem and its dependencies](verification/axioms.txt)
- [Kernel replay](verification/kernel.txt) and [101 selected signatures](verification/statements.txt)
- [Independent finite checks](verification/finite.txt) and [step-prime certificate](verification/step-prime-check.txt)
- [Attribution, license scope and document history](NOTICE.md)
- [Manual CI template](ci/lean.yml.example)

## Reuse and scope

The [MIT License](LICENSES/MIT.txt) covers independently created original
Lean code. [CC BY 4.0](LICENSES/CC-BY-4.0.txt) covers eligible original
writeups where rights permit. Third-party terms and attributions remain
in force. See [NOTICE.md](NOTICE.md) for the exact scope and suggested credit.

The conclusions apply to the specified coefficient family. The proofs do
not establish an inheritance principle for other prime detectors or the
infinitude of either prime family in Theorem 7.
