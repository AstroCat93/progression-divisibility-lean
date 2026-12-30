import Detectors.UnitOrders

/-!
# Small-prime unit rows, checked by kernel reduction

The reductions are over bounded residue domains. The depth and lifting
lemmas, rather than the finite computations alone, justify every precision.
-/
namespace Detector

def rowTwo (t : ℕ) : ℕ :=
  if t%8 = 1 then 7 else if t%8 = 5 then 8 else if t%16 = 7 then 10 else 9

def rowThree (t : ℕ) : ℕ :=
  if t%3 = 1 then 2 else if t%9 = 8 then 3 else 4

def rowFive (t : ℕ) : ℕ := if t%5 = 4 then 0 else 1
def rowSeven (t : ℕ) : ℕ := if t%7 = 3 ∨ t%7 = 5 then 1 else 0

set_option maxHeartbeats 1000000 in
theorem residues_two :
    (∀ x t : Fin 32, x.val%2 ≠ 0 → t.val%2 ≠ 0 → rowTwo t ≤ score 2 5 x t) ∧
    (∀ t : Fin 32, t.val%2 ≠ 0 → ∃ x : Fin 6, x.val%2 ≠ 0 ∧
      clear 2 5 x t ∧ score 2 5 x t = rowTwo t) := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem residues_three :
    (∀ x t : Fin 27, x.val%3 ≠ 0 → t.val%3 ≠ 0 → rowThree t ≤ score 3 3 x t) ∧
    (∀ t : Fin 27, t.val%3 ≠ 0 → ∃ x : Fin 6, x.val%3 ≠ 0 ∧
      clear 3 3 x t ∧ score 3 3 x t = rowThree t) := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem residues_five :
    (∀ x t : Fin 25, x.val%5 ≠ 0 → t.val%5 ≠ 0 →
      rowFive t ≤ score 5 2 x t ∧
        (t.val%5 = 1 → 2 ≤ score 5 2 x t ∨ 5 ∣ x.val^2+t.val)) ∧
    (∀ t : Fin 25, t.val%5 ≠ 0 →
      (∃ x : Fin 7, x.val%5 ≠ 0 ∧ clear 5 2 x t ∧
        score 5 2 x t = rowFive t ∧ (5 ∣ x.val^2+t.val → t.val%5 = 1)) ∧
      (t.val%5 = 1 → ∃ x : Fin 7, x.val%5 ≠ 0 ∧ clear 5 2 x t ∧
        score 5 2 x t = 2 ∧ ¬5 ∣ x.val^2+t.val)) := by
  constructor
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1000000 in
theorem residues_seven :
    (∀ x t : Fin 7, x.val%7 ≠ 0 → t.val%7 ≠ 0 → rowSeven t ≤ score 7 1 x t) ∧
    (∀ t : Fin 49, t.val%7 ≠ 0 → ∃ x : Fin 9, x.val%7 ≠ 0 ∧
      clear 7 2 x t ∧ score 7 2 x t = rowSeven t ∧ ¬7 ∣ x.val^2+t.val) := by decide +kernel

end Detector
