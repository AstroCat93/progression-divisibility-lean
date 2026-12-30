import Detectors
open Lean
run_cmd do
  let env ← getEnv
  let decls := env.constants.toList.filterMap fun (n,ci) =>
    if (`Detector).isPrefixOf n && ci.isTheorem && !n.isInternal then some n else none
  let (_, st) := ((decls.forM Lean.CollectAxioms.collect).run env).run {}
  logInfo m!"Union of {decls.length} theorem dependencies = {st.axioms}"
  for a in st.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "Unexpected dependency {a}"

#print axioms Detector.local_test
#print axioms Detector.g_local
#print axioms Detector.two_weights
#print axioms Detector.counter208
#print axioms Detector.maximum_reduced
#print axioms Detector.sharp_weight_set
#print axioms Detector.realize_odd
#print axioms Detector.infinite_nesting
#print axioms Detector.line_formula
#print axioms Detector.powers_iff
#print axioms Detector.uniform_bound
#print axioms Detector.pure_attains
#print axioms Detector.slots_length
#print axioms Detector.g_formula
#print axioms Detector.joint_formula
#print axioms Detector.exactG_spec
#print axioms Detector.exactJoint_spec
#print axioms Detector.indistinguishable
#print axioms Detector.arbitrary_multiplicity
#print axioms Detector.failure_requires
#print axioms Detector.four_weights_2048
#print axioms Detector.unit_formula
#print axioms Detector.eleven_two
#print axioms Detector.nonunit_odd
#print axioms Detector.nonunit_two
#print axioms Detector.pure_signed
#print axioms Detector.first_failure
#print axioms Detector.twelve_first
#print axioms Detector.deep_exact
#print axioms Detector.table94208
#print axioms Detector.fixed_target
#print axioms Detector.joint_two_table
#print axioms Detector.empty_nesting
#print axioms Detector.Reduced.support_eq
#print axioms Detector.paired_example
#print axioms Detector.step208
#print axioms Detector.productG_spec
#print axioms Detector.productJoint_spec
#print axioms Detector.evaluate_iff
#print axioms Detector.examples_correct
