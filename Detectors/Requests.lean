import Detectors.ProductCalculator

/-!
# The calculator interface and its test rows

The actual weight parsing and request validation used by Main.lean are
shared with the proofs. The entry point separately parses step and shift.
-/
namespace Detector

/-- A transparent decimal reader, so literal labels reduce in the kernel. -/
def weightOf (s : String) : Option ℕ :=
  if !s.toList.isEmpty && s.toList.all (·.isDigit) then
    some <| s.toList.foldl (fun n c => n*10 + (c.toNat - '0'.toNat)) 0
  else none

def evaluate (k : String) (a : ℕ) (b : ℤ) : Option ℕ := do
  guard (0 < a)
  if k = "all" then return productJoint a b
  let w ← weightOf k
  guard (6 ≤ w ∧ w % 2 = 0)
  return productG w a b

variable {k : String} {a n w : ℕ} {b : ℤ}

theorem evaluate_all (ha : 0 < a) (X : ℕ) :
    evaluate "all" a b = some (joint a b X) := by
  simp [evaluate,ha,productJoint_spec ha b X]

theorem evaluate_single (ha : 0 < a) (hne : k ≠ "all") (hw : weightOf k = some w)
    (h6 : 6 ≤ w) (he : Even w) (X : ℕ) :
    evaluate k a b = some (G w a b X) := by
  simp [evaluate,ha,hne,hw,h6,Nat.even_iff.mp he,productG_spec ha he h6 b X]

def Correct (X : ℕ) (k : String) (a : ℕ) (b : ℤ) (n : ℕ) : Prop :=
  0 < a ∧ ((k = "all" ∧ joint a b X = n) ∨
    (k ≠ "all" ∧ ∃ w : ℕ, weightOf k = some w ∧ 6 ≤ w ∧ Even w ∧ G w a b X = n))

theorem Correct.result {X : ℕ} (h : Correct X k a b n) : evaluate k a b = some n := by
  rcases h with ⟨ha,⟨rfl,rfl⟩|⟨hne,w,hw,h6,he,rfl⟩⟩
  · exact evaluate_all ha X
  exact evaluate_single ha hne hw h6 he X

def examples : List (String × ℕ × ℤ × ℕ) :=
  [("6",16,7,512),("all",16,7,128),("all",16,-9,128),
   ("6",5040,4007,483840),("all",5040,4007,120960),
   ("10",56,28,7),("10",8,28,1),("all",1,0,1),
   ("6",208,56,130),("8",208,56,5),("10",208,56,65),("all",208,56,5),
   ("6",208,88,130),("8",208,88,5),("10",208,88,65),("all",208,88,5),
   ("6",288,114,128),("8",288,114,16),("10",288,114,32),
   ("all",96,4,3),("all",96,68,18),("all",512,2,16),
   ("6",81,9,1),("10",81,9,3),("6",81,36,3),("10",81,36,1),
   ("6",512,2,64),("8",512,2,32),("10",512,2,16),("8",16,7,128),
   ("40",2187,3,243),("54",3125,5,625),
   ("6",2048,1024,2047),("8",2048,1024,2047),("10",2048,1024,2047),
   ("12",2048,1024,2047),("14",2048,1024,1),("all",2048,1024,1),
   ("6",94208,3072,32752),("8",94208,3072,2047),("10",94208,3072,2047),
   ("12",94208,3072,2047),("14",94208,3072,1),("all",94208,3072,1),
   ("6",94208,7168,32752),("8",94208,7168,2047),("10",94208,7168,2047),
   ("12",94208,7168,2047),("14",94208,7168,23),("all",94208,7168,23)]

theorem evaluate_iff (X : ℕ) : evaluate k a b = some n ↔ Correct X k a b n := by
  refine ⟨fun h => ?_,fun h => h.result⟩
  by_cases ha : 0 < a
  · refine ⟨ha,?_⟩
    by_cases hk : k = "all"
    · subst k
      rw [evaluate_all ha X] at h
      exact .inl ⟨rfl,Option.some.inj h⟩
    right
    refine ⟨hk,?_⟩
    cases hw : weightOf k with
    | none => simp [evaluate,ha,hk,hw] at h
    | some w =>
      by_cases hv : 6 ≤ w ∧ w % 2 = 0
      · have he := Nat.even_iff.mpr hv.2
        rw [evaluate_single ha hk hw hv.1 he X] at h
        exact ⟨w,rfl,hv.1,he,Option.some.inj h⟩
      simp [evaluate,ha,hk,hw,hv] at h
      cases h
  simp [evaluate,ha] at h
  cases h

end Detector
