# From the papers to the Lean statements

The [manuscript](../paper/Divisibility-on-arithmetic-progressions.pdf) and
[supplement](../paper/Step-prime-supplement.pdf) give the mathematical questions.
This guide identifies the formal statements and the exact domain of each result.
Names below are in the namespace `Detector`. The proof files are under
[`Detectors/`](../Detectors). [Review.lean](../Review.lean) asks Lean to print
101 signatures. [The transcript](../verification/statements.txt) records the result.
The [proof index](Theorems.md) links each reviewed statement directly to its
source and dependency output. All names use the public namespace, including
those that are fields of structures.

## What is being computed

Let $A>0$ be the step, $B$ a signed shift, $X$ the cutoff and $k$ even with
$k\ge6$. Set $s=k-5$, $c_1=6$ and $c_s=24$ at the other admissible exponents.
The index is always positive, including when the formal cutoff is 0.

$$
b_k(n)=\frac{1}{c_s}\sum_{de=n}d^s(d^2-1)(e^2-1).
$$

| Paper | Lean | Exact interpretation |
| --- | --- | --- |
| $c_s,N_s,b_k$ | [Base](../Detectors/Base.lean) · `den`, `num`, `coefficient` | Ordered factor pairs with no repeated central term. `b s n` uses the exponent. `coefficient k n` takes the weight. |
| Signed formulas in (1) | [Moments](../Detectors/Moments.lean) · `weight_six`, `weight_ge_eight` | The signed divisor identities hold in the integers after multiplication by the proper denominator. `den_mul_b` proves exact division. |
| Prime detection | `b_zero_iff_prime`, `coefficient_one` | The equivalence begins at 2. At 1 all coefficients are zero. |
| Positive tail | `Tail A B X n` | $n>0$, $X\le n$ and $n\equiv B\pmod A$. |
| Individual and simultaneous gcd | `G k A B X`, `joint A B X` | Actual gcds of sets. `dvd_g_iff`, `dvd_all_weights` recover the universal divisibility conditions. `g_pos`, `joint_pos` rule out a zero gcd. |
| Orders at the output prime | `E p k A B X`, `Estar p A B X` | Valuations of the positive gcds. A local conclusion describes just one prime. |
| Arbitrary tails | [Period](../Detectors/Period.lean) · `g_tail`, `joint_tail` | Both gcds are identical for every pair of cutoffs, including 0 and 1. |

## 1. Exact gcd on a prescribed progression

The class can be nonreduced. Write $D=\gcd(A,|B|)$, $a=A/D$,
$U=\prod_{p\mid a}p^{v_p(D)}$, $L=D/U$. The signed integer $B/U$ has a
nonnegative representative $C$ modulo $aL$. The structure `Reduced`
expresses these conditions without negative natural-number division.
[Coordinates](../Detectors/Coordinates.lean) proves `Reduced.gcd_eq`,
`Reduced.a_eq`, `Reduced.support_eq`, `Reduced.L_eq` and `Reduced.quotient`. The calculator obtains a
witness by `decompose_spec`, including zero and negative shifts.
A reduced progression in the usual sense has $D=1$. The structure
`Reduced` is a coordinate system for **every** class.

1. [Local](../Detectors/Local.lean) · `local_test` proves both directions
   of the pair and square criterion. Its normalized forms are `g_local`,
   `E_local`, `joint_local`. If $p\mid a$, the extra exponent $j$ is zero.
   Otherwise $j\ge v_p(L)$. Precision $p^e$ for the coefficient uses
   $p^{e+v_p(c_s)}$ for the numerator. Dirichlet's theorem is used through
   mathlib's `Nat.forall_exists_prime_gt_and_eq_mod`.
2. [Lists](../Detectors/Lists.lean) and [FiniteLocal](../Detectors/FiniteLocal.lean)
   · `finite_local`, `g_slots`, `joint_slots`, `slots_length`. These give
   the constrained and free grids and the square test at 2, including the
   odd part of $a$. The list has at most 88 entries **per prime and weight**.
   For joint divisibility a pair with fixed part $h$ needs weight 6 and
   $2\tau(h)$ consecutive even weights starting at 8. A diagonal needs weight
   6 and $\tau(h)$ such weights.
3. [Minimum](../Detectors/Minimum.lean) · `raw_order` takes the gcd of
   absolute values before extracting its order. A vanishing entry imposes
   no extra restriction, including at 2. The entire valid list has positive
   gcd. Where a depth is capped, [Depth](../Detectors/Depth.lean) ·
   `clip_iff` tests divisibility through the cap. In particular zero reaches
   the cap. This handles the paper's infinite-order convention without
   assigning a finite order to a zero entry.
4. `g_external` and `joint_external` give the orders away from $6a$.
   The factor $L^2$ in the third coordinate for $s\ge3$ matters.
   `step56` checks $G_{10}(56,28)=7$ and $G_{10}(8,28)=1$.
5. [Assembly](../Detectors/Assembly.lean) · `g_formula`, `joint_formula`
   combine the local orders with the part of $\Gamma_s$ or $\Gamma_*$ coprime
   to $6a$. [Calculator](../Detectors/Calculator.lean) · `generator_spec`,
   `exactG_spec`, `exactJoint_spec` remove the need to supply a generator or
   class witness. [ProductCalculator](../Detectors/ProductCalculator.lean)
   proves `productG_eq` and `productJoint_eq` by replacing repeated divisor
   enumeration with products over prime powers. The executable uses this
   faster form.

**Unpacking the finite expressions.** Write $\sigma_i(U)=\sum_{d\mid U}d^i$,
and let $\tau(U)$ count positive divisors. Then

$$
\begin{aligned}
\Gamma_1&=\gcd(\sigma_1(U),\sigma_3(U)),\\
\Gamma_s&=\gcd(\sigma_s(U),\sigma_{s+2}(U),L^2\sigma_{s-2}(U)) &&(s\ge3),\\
\Gamma_*&=\gcd_{0\le i<\tau(U)}\sigma_{2i+1}(U).
\end{aligned}
$$

Keep the prime powers in $\Gamma$ away from $6a$. At primes dividing $6a$,
replace them by the powers obtained from the lists. For one weight the exponent
is the minimum numerator order less $v_p(c_s)$. Across weights it is the
minimum of the normalized orders. The list for a fixed prime depends on
the class and the chosen generator and is independent of any specified
precision. Different permitted generators give the same gcd by the formula.

The zero class $A\mid B$ has individual and all-weight gcd 1, by
`g_zero_class` and `joint_zero_class`.

## 2. Uniform bound and sharp values

[Uniform](../Detectors/Uniform.lean) · `uniform_bound` proves
$v_p(G_k)\le v_p(\sigma_{s+2}(U))+C_{p,s}$. The definition of `cap`
uses a finite **set** of exponent gaps, keeping coincident gaps once.
`cost_le_gaps` accounts for normalization. `uniform_pure` and
`uniform_reduced` omit the zero first term in the two stated families.
`pure_maxima`, `pure_attains`, `reduced_maxima`, `reduced_attains`
give both bounds and witnesses.

| Output prime | 2 | 3 | 5 | 7 | At least 11 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Maximum order of $G_6$ | 9 | 3 | 1 | 1 | 0 |
| Maximum order of $G_*$ | 7 | 3 | 1 | 1 | 0 |

[Attainment](../Detectors/Attainment.lean) · `maximum_reduced` proves
divisibility by the maxima in the direction $G_6\mid483840$ and
$G_*\mid120960$ for every coprime class. `sharp5040` proves equality for
both at step 5040 and shift 4007.

## 3. Local orders at a prime-power step

For $A=p^\alpha$ with $A\nmid B$, set $v=v_p(|B|)$ and $f=\alpha-v>0$.
The paper writes $g$ for $v$. [NonunitTwo](../Detectors/NonunitTwo.lean) ·
`pure_signed` provides the stripped representative $C$ and formula for
every signed shift. `pure_formula` accepts any nonnegative representative
satisfying the displayed congruence. The exact branches are in `pureOrder`.

- [UnitFormula](../Detectors/UnitFormula.lean) · `unit_formula` for $v=0$
  includes all eight odd classes modulo 16, the two branches at 3, both
  terms at 5 and the split at 7. The large-prime square condition uses
  Euler's criterion, proved equivalent in `unit_large_square_criterion`.
- [ClassDepth](../Detectors/ClassDepth.lean) · `nonunit_odd` for $v>0$
  handles the exceptional weight 6 at 3 separately. With $m=s+1$, $t=v_p(m)$,
  $u=m/p^t$ and $r=2v$, `liftSize` and `liftLambda` include the extra
  gains when $t=r$. At 3 the gains are additive for $u\equiv1\pmod3$
  and $u\equiv4\pmod9$. At 5 the gain is one for $u\equiv2\pmod5$.
  The finite residue calculations in [TieTables](../Detectors/TieTables.lean)
  follow reductions valid at arbitrary depth.
- **Proposition 1** · `nonunit_two` proves the six fixed-product rule.
  `fixedSix` evaluates the cleared pair at powers of 5. `fixedOrder`
  incorporates the extra square term when $C\equiv1\pmod8$.
  `dyadicOrder` takes the compatible residues modulo 8 if $f<3$.
  This proof works with integral polynomials and congruences.

For a unit at 2 the table of numerator orders for residues
$1,3,5,7,9,11,13,15\bmod16$ is $7,9,8,10,6,9,8,9$. Minimize over the residues
compatible with the shift before deducting $v_2(c_s)$. For nonunits the
square term is indispensable. At step 96, shifts 4 and 68 yield different
orders at 2 even though their local data at 2 coincide. The square must
also be possible modulo 3.

`eleven_two` and `nonunit11` check the unit and nonunit examples at 11.
The earlier Conjecture 6.1 correction concerns the specific divisibility
$11\mid b_{10}(11n+2)$ for positive indices, with exact gcd order one.
`deep_exact` checks $G_{40}(2187,3)=243$ and $G_{54}(3125,5)=625$.

## Proposition 2 and the step-prime supplement

At a prime-power step $A=p^\alpha$ with $\alpha\ge1$, the complete
two-weight identity is

$$
v_p(G_*)=\min\{v_p(G_6),v_p(G_{10})\}.
$$

| Claim | Precise scope and proof |
| --- | --- |
| Two weights suffice | [TwoWeights](../Detectors/TwoWeights.lean) · `two_weights`, `two_weights_family`, `two_weights_reduced`. One can replace 10 by any $10+4i$ with $i\ge0$. The general reduced-coordinate statement requires $U=p^v$, allowing $v=0$. |
| Which sets of weights work | [ThreeOrders](../Detectors/ThreeOrders.lean) · `sharp_weight_set`. Among sets of allowed weights, a set works universally exactly when it contains 6 and at least one $10+4i$. `Recovers` uses divisibility by every $p^e$, including $e=0$, so no nonempty-set convention for minima is needed. |
| Exact obstruction to 6 and 8 | [SharpWeights](../Detectors/SharpWeights.lean) · `six_eight_obstruction`. Failure occurs exactly for $p=2$, $\alpha\ge9$, $B\equiv2\pmod{512}$. See also `critical_triple`, `at512`, `twelve_first`. At weight 12 the first order-5 input in the positive class $2\bmod512$ is 32,258. |
| Explicit simultaneous orders | `joint_unit_table`, `joint_two_table`, `joint_three_table`, `joint_large_table`, with `joint_zero_class` covering the zero class. The distinct behaviors at shifts 9 and 36 modulo 81 are `first81` and `high81`. |
| Necessary condition for failure | [Failure](../Detectors/Failure.lean) · `failure_requires`. Some other prime $q$ must have $0<v_q(\lvert B\rvert)<v_q(A)$. The zero-shift class passes directly. `two_coprime` covers all coprime classes. The condition on $q$ alone is insufficient. |
| Minimal composite-step failure | [Smallest](../Detectors/Smallest.lean) · `first_failure`. For every positive step up to 208, prime $p$ dividing it, signed shift and cutoff, failure occurs exactly for $(A,p)=(208,13)$ and $B\equiv56,88\pmod{208}$. `counter208` gives the four orders and [the direct witnesses](../Detectors/Counter208.lean) are in `residues208`. `step208` gives the complete integer answers for the two representatives. |
| Other examples | `small96`, `orders288`, `four_weights_2048`. The first detects the extra square condition at 2. The orders at 2 for weights 6, 8 and 10 at step 288 and shift 114 are 7, 4 and 5. At $(2048,1024)$ the first four integer gcds are 2047, then weight 14 and the joint gcd are 1. |

**How minimality was proved.** The Lean argument differs from the independent
Python certificate. It first restricts any failure to two primes $p,q$
with $p q^2\mid A$, $p\ne q$ and $q\mid B$. Thus $q$ is among 2, 3, 5 and 7
and $p<53$. [Recurrence](../Detectors/Recurrence.lean), [LowPowers](../Detectors/LowPowers.lean),
[EvenBound](../Detectors/EvenBound.lean), [Mixed](../Detectors/Mixed.lean) and
[Sufficient](../Detectors/Sufficient.lean) prove sufficient order bounds
for all higher odd exponents. [BoundChecks](../Detectors/BoundChecks.lean)
uses finite kernel reduction of coefficient witnesses to get **upper** bounds
on the two individual orders. [Smallest](../Detectors/Smallest.lean) puts
the implications together for every signed class. A witness for an upper
bound need not survive deletion of initial inputs because tail invariance
has already been proved. The independent program uses the different
finite-difference strategy in the supplement, page 4.

## 4. Every positive odd value occurs

[OddValues](../Detectors/OddValues.lean) · `realize_odd` proves the
displayed construction for every odd $N$, including 1. If
$q\equiv1\pmod{72N}$ is prime and $U=q^{N-1}$, then $G_*(qU,2U)=N$.
`every_odd` supplies existence for every cutoff simultaneously.

## 5. The nesting dichotomy

[Chains](../Detectors/Chains.lean) · `finite_nesting` proves stabilization
for each fixed weight and separately for the simultaneous gcd when only
finitely many step primes are allowed. The index of stabilization may depend
on the weight. [Refinement](../Detectors/Refinement.lean) · `infinite_nesting`
gives strict refinements from any permitted start for an arbitrary prescribed
sequence of positive divisors when the allowed set of primes is infinite.
The step exponents are unrestricted. In Lean target number $i$ is imposed on
stage $i+1$, leaving stage 0 equal to the chosen start.

`unbounded_joint_iff` and `unbounded_weight_iff` characterize the existence
of a chain unbounded at any one fixed output prime. `infinite_shifts`
covers every member of a finite nonempty set of signed translates.
`empty_nesting` shows that the infinite-set construction can even force
an empty intersection of positive indices. `composite_pairs` explains the
limitation for twin primes. `long_blocks` gives arbitrarily late runs of
any prescribed length with simultaneous divisibility on a fixed progression.

## 6. A finite prefix of weights can hide arbitrarily many answers

[Prefix](../Detectors/Prefix.lean) · `indistinguishable` works for every
integer $K\ge6$ and every finite set of distinct eligible primes
$\ell\equiv3\pmod4$ with $(\ell-1)/2>K-3$. A `PrefixFamily` fixes
one step, one gcd of step and shift and identical individual gcds through
weight $K$. Each subset multiplies the empty-subset simultaneous value
by precisely the product of its primes. `PrefixFamily.count`,
`arbitrary_multiplicity` and `arbitrarily_large_ratio` prove distinctness
and the unbounded conclusions. The formal construction uses the stronger
auxiliary multiple $4U$ in place of the manuscript's least common multiple.
The existential statement permits this choice.

`table94208` proves the full two-row example, including the equality through
weight 12 and the distinct weight-14 and simultaneous values. `paired_primes`
and `paired_example` use 1409 and 643 to separate factors 23 and 47.
`wrong_sign` proves the obstruction from 277. The table below gives the individual gcds and their joint value.

| Step | Shift | $G_6$ | $G_8$ | $G_{10}$ | $G_{12}$ | $G_{14}$ | $G_*$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 94,208 | 3,072 | 32,752 | 2,047 | 2,047 | 2,047 | 1 | 1 |
| 94,208 | 7,168 | 32,752 | 2,047 | 2,047 | 2,047 | 23 | 23 |

### Proposition 3. A fixed target

[FixedTarget](../Detectors/FixedTarget.lean) · `fixed_target` supplies a
single finite list of weights for the decision $M\mid G_*$ when **$M$ is
specified first**. This list can depend on $M$. One may take 6 together with $s+5$ for odd $3\le s < w+\varphi(24M)$,
where $w$ is the largest prime exponent in $24M$. Theorem 6 excludes a fixed
prefix that determines the entire integer $G_*$ for all progressions.

## 7. Exact powers of two

[LineFormula](../Detectors/LineFormula.lean) · `line_formula` proves, for
every odd prime $q$ including 3,

$$
G_*(q^2,2q)=\frac{q+1}{\gcd(q+1,12)}
\,2^{[q\equiv1\pmod8]}.
$$

[Powers](../Detectors/Powers.lean) · `powers_iff` proves an equivalence.
The exponents of **exact** all-weight gcds $2^a$ are unbounded exactly if
the union of prime values $2^m-1$ and $3\cdot2^m-1$ with $m\ge2$ is infinite.
Whether that union is infinite stays open here. The refinement result in
Theorem 5 concerns divisibility and allows other prime factors.

## Correspondence limits

The claimed mathematical scope is the seven numbered statements, the three
numbered propositions, the described strengthening and counterexamples.
Some proofs use other arguments with the same hypotheses and conclusions.
The proof checker does not certify the prose, literature review, priority,
the analytic attribution to quasimodular forms or the historical computational
counts in the papers. No result here proves transfer to an arbitrary family
of prime detectors. The earlier conjecture example is separate from the general
classification. See [NOTICE.md](../NOTICE.md) for attribution.
