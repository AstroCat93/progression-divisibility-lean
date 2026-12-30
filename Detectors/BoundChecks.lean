import Detectors.Samples

/-!
# Upper witnesses up to step 208

For a possible second fixed prime q, write the step as p q² a and the
canonical shift as q b. The Boolean comparison marks the two explicit
exceptions or finds a numerical upper witness. Each statement below is
checked by the kernel. The reduction to this domain is proved separately.
-/
namespace Detector

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem checked_other7 : checkOther 7 = true := by decide +kernel
theorem checked_other5 : checkOther 5 = true := by decide +kernel
theorem checked_other3 : checkOther 3 = true := by decide +kernel
theorem checked_other2 : checkOther 2 = true := by decide +kernel

end Detector
