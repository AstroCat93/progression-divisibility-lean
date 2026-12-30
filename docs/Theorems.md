# Proof index

This index covers 101 selected statements. The source and axiom
inventories agree on 889 named theorems across 108 modules.
Each link opens the corresponding source line, signature or axiom report.
All declarations below are in the **Detector** namespace.

See the [mathematical guide](Results.md) for scope and the
[full dependency list](../verification/axioms.txt) for other results.

## Normalization, positivity and tail invariance

| Theorem | Proof | Lean output |
| --- | --- | --- |
| weight_six | [Moments.lean L97](../Detectors/Moments.lean#L97) | [Statement](../verification/statements.txt#L1) · [Axioms](../verification/axioms.txt#L461) |
| weight_ge_eight | [Moments.lean L107](../Detectors/Moments.lean#L107) | [Statement](../verification/statements.txt#L3) · [Axioms](../verification/axioms.txt#L462) |
| den_mul_b | [Base.lean L86](../Detectors/Base.lean#L86) | [Statement](../verification/statements.txt#L6) · [Axioms](../verification/axioms.txt#L30) |
| b_zero_iff_prime | [Base.lean L104](../Detectors/Base.lean#L104) | [Statement](../verification/statements.txt#L7) · [Axioms](../verification/axioms.txt#L33) |
| coefficient_one | [Coordinates.lean L85](../Detectors/Coordinates.lean#L85) | [Statement](../verification/statements.txt#L8) · [Axioms](../verification/axioms.txt#L115) |
| dvd_all_weights | [Base.lean L208](../Detectors/Base.lean#L208) | [Statement](../verification/statements.txt#L9) · [Axioms](../verification/axioms.txt#L46) |
| g_tail | [Period.lean L146](../Detectors/Period.lean#L146) | [Statement](../verification/statements.txt#L11) · [Axioms](../verification/axioms.txt#L567) |
| joint_tail | [Period.lean L150](../Detectors/Period.lean#L150) | [Statement](../verification/statements.txt#L12) · [Axioms](../verification/axioms.txt#L568) |

## Theorem 1 · Coordinates and exact formulas

| Theorem | Proof | Lean output |
| --- | --- | --- |
| exists_reduced | [Reduction.lean L52](../Detectors/Reduction.lean#L52) | [Statement](../verification/statements.txt#L13) · [Axioms](../verification/axioms.txt#L662) |
| Reduced.gcd_eq | [Coordinates.lean L14](../Detectors/Coordinates.lean#L14) | [Statement](../verification/statements.txt#L14) · [Axioms](../verification/axioms.txt#L107) |
| Reduced.a_eq | [Coordinates.lean L23](../Detectors/Coordinates.lean#L23) | [Statement](../verification/statements.txt#L15) · [Axioms](../verification/axioms.txt#L108) |
| Reduced.support_eq | [Coordinates.lean L29](../Detectors/Coordinates.lean#L29) | [Statement](../verification/statements.txt#L16) · [Axioms](../verification/axioms.txt#L110) |
| Reduced.L_eq | [Coordinates.lean L26](../Detectors/Coordinates.lean#L26) | [Statement](../verification/statements.txt#L18) · [Axioms](../verification/axioms.txt#L109) |
| Reduced.quotient | [Coordinates.lean L53](../Detectors/Coordinates.lean#L53) | [Statement](../verification/statements.txt#L19) · [Axioms](../verification/axioms.txt#L111) |
| local_test | [Local.lean L15](../Detectors/Local.lean#L15) | [Statement](../verification/statements.txt#L21) · [Axioms](../verification/axioms.txt#L394) |
| g_local | [Local.lean L49](../Detectors/Local.lean#L49) | [Statement](../verification/statements.txt#L25) · [Axioms](../verification/axioms.txt#L397) |
| E_local | [Local.lean L55](../Detectors/Local.lean#L55) | [Statement](../verification/statements.txt#L29) · [Axioms](../verification/axioms.txt#L398) |
| joint_local | [Local.lean L63](../Detectors/Local.lean#L63) | [Statement](../verification/statements.txt#L34) · [Axioms](../verification/axioms.txt#L399) |
| finite_local | [FiniteLocal.lean L82](../Detectors/FiniteLocal.lean#L82) | [Statement](../verification/statements.txt#L40) · [Axioms](../verification/axioms.txt#L235) |
| slots_length | [Lists.lean L129](../Detectors/Lists.lean#L129) | [Statement](../verification/statements.txt#L43) · [Axioms](../verification/axioms.txt#L378) |
| g_slots | [FiniteLocal.lean L104](../Detectors/FiniteLocal.lean#L104) | [Statement](../verification/statements.txt#L44) · [Axioms](../verification/axioms.txt#L236) |
| joint_slots | [FiniteLocal.lean L113](../Detectors/FiniteLocal.lean#L113) | [Statement](../verification/statements.txt#L47) · [Axioms](../verification/axioms.txt#L237) |
| raw_order | [Minimum.lean L89](../Detectors/Minimum.lean#L89) | [Statement](../verification/statements.txt#L50) · [Axioms](../verification/axioms.txt#L434) |
| g_external | [Gamma.lean L69](../Detectors/Gamma.lean#L69) | [Statement](../verification/statements.txt#L55) · [Axioms](../verification/axioms.txt#L272) |
| joint_external | [Geometric.lean L61](../Detectors/Geometric.lean#L61) | [Statement](../verification/statements.txt#L57) · [Axioms](../verification/axioms.txt#L277) |
| g_formula | [Assembly.lean L65](../Detectors/Assembly.lean#L65) | [Statement](../verification/statements.txt#L59) · [Axioms](../verification/axioms.txt#L4) |
| joint_formula | [Assembly.lean L74](../Detectors/Assembly.lean#L74) | [Statement](../verification/statements.txt#L61) · [Axioms](../verification/axioms.txt#L5) |
| exactG_spec | [Calculator.lean L75](../Detectors/Calculator.lean#L75) | [Statement](../verification/statements.txt#L64) · [Axioms](../verification/axioms.txt#L85) |
| exactJoint_spec | [Calculator.lean L81](../Detectors/Calculator.lean#L81) | [Statement](../verification/statements.txt#L66) · [Axioms](../verification/axioms.txt#L86) |
| g_zero_class | [ZeroClass.lean L66](../Detectors/ZeroClass.lean#L66) | [Statement](../verification/statements.txt#L67) · [Axioms](../verification/axioms.txt#L888) |
| joint_zero_class | [ZeroClass.lean L76](../Detectors/ZeroClass.lean#L76) | [Statement](../verification/statements.txt#L68) · [Axioms](../verification/axioms.txt#L889) |

## Theorem 2 · Sharp bounds

| Theorem | Proof | Lean output |
| --- | --- | --- |
| uniform_bound | [Uniform.lean L46](../Detectors/Uniform.lean#L46) | [Statement](../verification/statements.txt#L69) · [Axioms](../verification/axioms.txt#L856) |
| uniform_pure | [Coordinates.lean L74](../Detectors/Coordinates.lean#L74) | [Statement](../verification/statements.txt#L71) · [Axioms](../verification/axioms.txt#L114) |
| uniform_reduced | [Coordinates.lean L67](../Detectors/Coordinates.lean#L67) | [Statement](../verification/statements.txt#L73) · [Axioms](../verification/axioms.txt#L113) |
| pure_maxima | [Uniform.lean L110](../Detectors/Uniform.lean#L110) | [Statement](../verification/statements.txt#L75) · [Axioms](../verification/axioms.txt#L860) |
| reduced_maxima | [Uniform.lean L155](../Detectors/Uniform.lean#L155) | [Statement](../verification/statements.txt#L77) · [Axioms](../verification/axioms.txt#L862) |
| pure_attains | [Uniform.lean L117](../Detectors/Uniform.lean#L117) | [Statement](../verification/statements.txt#L79) · [Axioms](../verification/axioms.txt#L861) |
| reduced_attains | [Uniform.lean L162](../Detectors/Uniform.lean#L162) | [Statement](../verification/statements.txt#L86) · [Axioms](../verification/axioms.txt#L863) |
| maximum_reduced | [Attainment.lean L154](../Detectors/Attainment.lean#L154) | [Statement](../verification/statements.txt#L89) · [Axioms](../verification/axioms.txt#L16) |
| sharp5040 | [Attainment.lean L118](../Detectors/Attainment.lean#L118) | [Statement](../verification/statements.txt#L91) · [Axioms](../verification/axioms.txt#L15) |

## Theorem 3 and Proposition 1 · All prime-power cases

| Theorem | Proof | Lean output |
| --- | --- | --- |
| unit_formula | [UnitFormula.lean L19](../Detectors/UnitFormula.lean#L19) | [Statement](../verification/statements.txt#L92) · [Axioms](../verification/axioms.txt#L864) |
| nonunit_odd | [ClassDepth.lean L91](../Detectors/ClassDepth.lean#L91) | [Statement](../verification/statements.txt#L95) · [Axioms](../verification/axioms.txt#L106) |
| nonunit_two | [NonunitTwo.lean L81](../Detectors/NonunitTwo.lean#L81) | [Statement](../verification/statements.txt#L98) · [Axioms](../verification/axioms.txt#L476) |
| pure_signed | [NonunitTwo.lean L122](../Detectors/NonunitTwo.lean#L122) | [Statement](../verification/statements.txt#L101) · [Axioms](../verification/axioms.txt#L479) |
| pure_formula | [NonunitTwo.lean L93](../Detectors/NonunitTwo.lean#L93) | [Statement](../verification/statements.txt#L108) · [Axioms](../verification/axioms.txt#L477) |

## Proposition 2 and the step-prime supplement

| Theorem | Proof | Lean output |
| --- | --- | --- |
| joint_unit_table | [JointOdd.lean L54](../Detectors/JointOdd.lean#L54) | [Statement](../verification/statements.txt#L111) · [Axioms](../verification/axioms.txt#L321) |
| joint_two_table | [JointDyadic.lean L114](../Detectors/JointDyadic.lean#L114) | [Statement](../verification/statements.txt#L114) · [Axioms](../verification/axioms.txt#L318) |
| joint_three_table | [JointOdd.lean L9](../Detectors/JointOdd.lean#L9) | [Statement](../verification/statements.txt#L118) · [Axioms](../verification/axioms.txt#L319) |
| joint_large_table | [JointOdd.lean L34](../Detectors/JointOdd.lean#L34) | [Statement](../verification/statements.txt#L121) · [Axioms](../verification/axioms.txt#L320) |
| two_weights | [TwoWeights.lean L85](../Detectors/TwoWeights.lean#L85) | [Statement](../verification/statements.txt#L124) · [Axioms](../verification/axioms.txt#L841) |
| two_weights_family | [TwoWeights.lean L78](../Detectors/TwoWeights.lean#L78) | [Statement](../verification/statements.txt#L126) · [Axioms](../verification/axioms.txt#L840) |
| two_weights_reduced | [TwoWeights.lean L72](../Detectors/TwoWeights.lean#L72) | [Statement](../verification/statements.txt#L128) · [Axioms](../verification/axioms.txt#L839) |
| six_eight_obstruction | [SharpWeights.lean L80](../Detectors/SharpWeights.lean#L80) | [Statement](../verification/statements.txt#L130) · [Axioms](../verification/axioms.txt#L751) |
| sharp_weight_set | [ThreeOrders.lean L99](../Detectors/ThreeOrders.lean#L99) | [Statement](../verification/statements.txt#L133) · [Axioms](../verification/axioms.txt#L808) |
| critical_triple | [JointDyadic.lean L19](../Detectors/JointDyadic.lean#L19) | [Statement](../verification/statements.txt#L135) · [Axioms](../verification/axioms.txt#L313) |
| failure_requires | [Failure.lean L37](../Detectors/Failure.lean#L37) | [Statement](../verification/statements.txt#L141) · [Axioms](../verification/axioms.txt#L228) |
| two_coprime | [Failure.lean L57](../Detectors/Failure.lean#L57) | [Statement](../verification/statements.txt#L144) · [Axioms](../verification/axioms.txt#L229) |
| first_failure | [Smallest.lean L70](../Detectors/Smallest.lean#L70) | [Statement](../verification/statements.txt#L146) · [Axioms](../verification/axioms.txt#L771) |
| counter208 | [Counter208.lean L54](../Detectors/Counter208.lean#L54) | [Statement](../verification/statements.txt#L149) · [Axioms](../verification/axioms.txt#L122) |

## Theorem 4 · Odd values

| Theorem | Proof | Lean output |
| --- | --- | --- |
| realize_odd | [OddValues.lean L87](../Detectors/OddValues.lean#L87) | [Statement](../verification/statements.txt#L152) · [Axioms](../verification/axioms.txt#L494) |
| every_odd | [OddValues.lean L121](../Detectors/OddValues.lean#L121) | [Statement](../verification/statements.txt#L154) · [Axioms](../verification/axioms.txt#L495) |

## Theorem 5 · Chains and translates

| Theorem | Proof | Lean output |
| --- | --- | --- |
| finite_nesting | [Chains.lean L110](../Detectors/Chains.lean#L110) | [Statement](../verification/statements.txt#L155) · [Axioms](../verification/axioms.txt#L99) |
| infinite_nesting | [Refinement.lean L131](../Detectors/Refinement.lean#L131) | [Statement](../verification/statements.txt#L159) · [Axioms](../verification/axioms.txt#L678) |
| infinite_shifts | [Refinement.lean L113](../Detectors/Refinement.lean#L113) | [Statement](../verification/statements.txt#L167) · [Axioms](../verification/axioms.txt#L677) |
| unbounded_joint_iff | [Refinement.lean L180](../Detectors/Refinement.lean#L180) | [Statement](../verification/statements.txt#L174) · [Axioms](../verification/axioms.txt#L682) |
| unbounded_weight_iff | [Refinement.lean L192](../Detectors/Refinement.lean#L192) | [Statement](../verification/statements.txt#L177) · [Axioms](../verification/axioms.txt#L683) |
| empty_nesting | [EmptyIntersection.lean L32](../Detectors/EmptyIntersection.lean#L32) | [Statement](../verification/statements.txt#L180) · [Axioms](../verification/axioms.txt#L198) |
| composite_pairs | [Refinement.lean L140](../Detectors/Refinement.lean#L140) | [Statement](../verification/statements.txt#L189) · [Axioms](../verification/axioms.txt#L679) |
| long_blocks | [Refinement.lean L148](../Detectors/Refinement.lean#L148) | [Statement](../verification/statements.txt#L191) · [Axioms](../verification/axioms.txt#L680) |

## Theorem 6 and Proposition 3 · Prefixes and fixed targets

| Theorem | Proof | Lean output |
| --- | --- | --- |
| indistinguishable | [Prefix.lean L40](../Detectors/Prefix.lean#L40) | [Statement](../verification/statements.txt#L195) · [Axioms](../verification/axioms.txt#L587) |
| PrefixFamily.count | [Prefix.lean L59](../Detectors/Prefix.lean#L59) | [Statement](../verification/statements.txt#L196) · [Axioms](../verification/axioms.txt#L589) |
| arbitrary_multiplicity | [Prefix.lean L88](../Detectors/Prefix.lean#L88) | [Statement](../verification/statements.txt#L198) · [Axioms](../verification/axioms.txt#L592) |
| arbitrarily_large_ratio | [Prefix.lean L95](../Detectors/Prefix.lean#L95) | [Statement](../verification/statements.txt#L202) · [Axioms](../verification/axioms.txt#L593) |
| fixed_target | [FixedTarget.lean L79](../Detectors/FixedTarget.lean#L79) | [Statement](../verification/statements.txt#L210) · [Axioms](../verification/axioms.txt#L243) |

## Theorem 7 · Exact powers of two

| Theorem | Proof | Lean output |
| --- | --- | --- |
| line_formula | [LineFormula.lean L107](../Detectors/LineFormula.lean#L107) | [Statement](../verification/statements.txt#L212) · [Axioms](../verification/axioms.txt#L347) |
| powers_iff | [Powers.lean L119](../Detectors/Powers.lean#L119) | [Statement](../verification/statements.txt#L214) · [Axioms](../verification/axioms.txt#L585) |

## Illustrations and counterexamples

| Theorem | Proof | Lean output |
| --- | --- | --- |
| eleven_two | [UnitFormula.lean L44](../Detectors/UnitFormula.lean#L44) | [Statement](../verification/statements.txt#L215) · [Axioms](../verification/axioms.txt#L865) |
| nonunit11 | [ExtraSamples.lean L30](../Detectors/ExtraSamples.lean#L30) | [Statement](../verification/statements.txt#L216) · [Axioms](../verification/axioms.txt#L212) |
| deep_exact | [ExtraSamples.lean L71](../Detectors/ExtraSamples.lean#L71) | [Statement](../verification/statements.txt#L217) · [Axioms](../verification/axioms.txt#L216) |
| exact81 | [ExtraSamples.lean L93](../Detectors/ExtraSamples.lean#L93) | [Statement](../verification/statements.txt#L218) · [Axioms](../verification/axioms.txt#L218) |
| first81 | [ThreeOrders.lean L83](../Detectors/ThreeOrders.lean#L83) | [Statement](../verification/statements.txt#L219) · [Axioms](../verification/axioms.txt#L807) |
| high81 | [ThreeOrders.lean L65](../Detectors/ThreeOrders.lean#L65) | [Statement](../verification/statements.txt#L220) · [Axioms](../verification/axioms.txt#L806) |
| at512 | [SharpWeights.lean L69](../Detectors/SharpWeights.lean#L69) | [Statement](../verification/statements.txt#L221) · [Axioms](../verification/axioms.txt#L749) |
| twelve_first | [ExtraSamples.lean L15](../Detectors/ExtraSamples.lean#L15) | [Statement](../verification/statements.txt#L223) · [Axioms](../verification/axioms.txt#L211) |
| small96 | [SmallSteps.lean L20](../Detectors/SmallSteps.lean#L20) | [Statement](../verification/statements.txt#L225) · [Axioms](../verification/axioms.txt#L753) |
| orders288 | [SmallSteps.lean L105](../Detectors/SmallSteps.lean#L105) | [Statement](../verification/statements.txt#L226) · [Axioms](../verification/axioms.txt#L758) |
| step16 | [Numerical.lean L13](../Detectors/Numerical.lean#L13) | [Statement](../verification/statements.txt#L227) · [Axioms](../verification/axioms.txt#L480) |
| step56 | [ExtraSamples.lean L118](../Detectors/ExtraSamples.lean#L118) | [Statement](../verification/statements.txt#L228) · [Axioms](../verification/axioms.txt#L220) |
| step81 | [Numerical.lean L80](../Detectors/Numerical.lean#L80) | [Statement](../verification/statements.txt#L229) · [Axioms](../verification/axioms.txt#L484) |
| step96 | [Numerical.lean L117](../Detectors/Numerical.lean#L117) | [Statement](../verification/statements.txt#L230) · [Axioms](../verification/axioms.txt#L487) |
| step208 | [Numerical.lean L60](../Detectors/Numerical.lean#L60) | [Statement](../verification/statements.txt#L231) · [Axioms](../verification/axioms.txt#L483) |
| step288 | [Numerical.lean L87](../Detectors/Numerical.lean#L87) | [Statement](../verification/statements.txt#L233) · [Axioms](../verification/axioms.txt#L485) |
| step512 | [Numerical.lean L100](../Detectors/Numerical.lean#L100) | [Statement](../verification/statements.txt#L234) · [Axioms](../verification/axioms.txt#L486) |
| four_weights_2048 | [Examples.lean L73](../Detectors/Examples.lean#L73) | [Statement](../verification/statements.txt#L236) · [Axioms](../verification/axioms.txt#L209) |
| table94208 | [Lower94208.lean L125](../Detectors/Lower94208.lean#L125) | [Statement](../verification/statements.txt#L241) · [Axioms](../verification/axioms.txt#L423) |
| paired_example | [Prefix.lean L134](../Detectors/Prefix.lean#L134) | [Statement](../verification/statements.txt#L248) · [Axioms](../verification/axioms.txt#L595) |
| wrong_sign | [Prefix.lean L145](../Detectors/Prefix.lean#L145) | [Statement](../verification/statements.txt#L254) · [Axioms](../verification/axioms.txt#L596) |

## Executable calculation

| Theorem | Proof | Lean output |
| --- | --- | --- |
| productG_spec | [ProductCalculator.lean L122](../Detectors/ProductCalculator.lean#L122) | [Statement](../verification/statements.txt#L255) · [Axioms](../verification/axioms.txt#L623) |
| productJoint_spec | [ProductCalculator.lean L126](../Detectors/ProductCalculator.lean#L126) | [Statement](../verification/statements.txt#L257) · [Axioms](../verification/axioms.txt#L624) |
| evaluate_iff | [Requests.lean L62](../Detectors/Requests.lean#L62) | [Statement](../verification/statements.txt#L258) · [Axioms](../verification/axioms.txt#L694) |
| examples_correct | [DemoChecks.lean L101](../Detectors/DemoChecks.lean#L101) | [Statement](../verification/statements.txt#L260) · [Axioms](../verification/axioms.txt#L149) |
