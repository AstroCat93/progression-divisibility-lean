import Detectors.ExtraSamples
import Detectors.Examples

/-!
# A small numerical upper bound for the two progressions of step 94208
-/
namespace Detector
variable {s X r : ℕ}

def sampleFour (s r : ℕ) :=
  let v := fun n => scan s n 630 / den s
  Nat.gcd (Nat.gcd (v r) (v (r+94208))) (Nat.gcd (v (r+2*94208)) (v (r+4*94208)))

def targetFour (s r : ℕ) :=
  if s = 1 then 32752 else if s = 9 then (if r = 3072 then 1 else 23) else 2047

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem sampleFour_eq (hs : Odd s) (hl : s ≤ 9) (hr : r = 3072 ∨ r = 7168) :
    sampleFour s r = targetFour s r := by
  rcases short_odd hs hl with rfl|rfl|rfl|rfl|rfl <;>
    rcases hr with rfl|rfl <;> decide +kernel

theorem upper94208 (hs : Odd s) (hl : s ≤ 9) (hr : r = 3072 ∨ r = 7168) (X : ℕ) :
    g s 94208 r X ∣ targetFour s r := by
  have h (i : ℕ) (hi : i ≤ 4) :
      g s 94208 r X ∣ scan s (r+i*94208) 630 / den s := by
    rw [scan_eq (by omega) (by omega),g_tail (by decide) hs _ X 0]
    apply (dvd_g_iff (by decide) hs).mp (dvd_refl _)
    refine ⟨by omega,Nat.zero_le _,Int.natCast_modEq_iff.mpr ?_⟩
    simp [Nat.ModEq,Nat.add_mod]
  rw [← sampleFour_eq hs hl hr]
  exact Nat.dvd_gcd (Nat.dvd_gcd (h 0 (by decide)) (h 1 (by decide)))
    (Nat.dvd_gcd (h 2 (by decide)) (h 4 (by decide)))

end Detector
