import Detectors.TieReduction

/-!
# Small exceptional tables

The only residue enumerations for the ties use at most 27 possible quotients
and the six fixed generator powers. Lean's kernel evaluates them.
-/
namespace Detector
variable {r u v g s w : ℕ}

def gainThree (u : ℕ) : ℕ :=
  (if u%3 = 1 then 1 else 0) + (if u%9 = 4 then 1 else 0)
def gainFive (u : ℕ) : ℕ := if u%5 = 2 then 1 else 0

set_option maxRecDepth 3000 in
theorem table_triple : ∀ b : Fin 27,
    SharpSix 3 (gainThree b) (reducedThree 9 b) ∧
    SharpSix 3 (gainThree b) (reducedThree 0 b) := by
  decide +kernel

set_option maxRecDepth 3000 in
theorem table_quint : ∀ b : Fin 25, SharpSix 5 (gainFive (2*b)) (reducedFive 0 b) := by
  decide +kernel

theorem gen3 : Generator 3 2 :=
  (candidate_iff Nat.prime_three (by decide)).mp (by decide)

theorem gen5 : Generator 5 2 :=
  (candidate_iff (by decide : Nat.Prime 5) (by decide)).mp (by decide)

theorem reduced_three_order (hr : 2 ≤ r) (u : ℕ) :
    SharpSix 3 (gainThree u) (reducedThree (3^r) u) := by
  have hu : (u:ℤ) ≡ ((u%27:ℕ):ℤ) [ZMOD (3:ℤ)^3] := by unfold Int.ModEq;omega
  have ht : gainThree u < 3 := by unfold gainThree;split_ifs <;> decide
  have hb := table_triple ⟨u%27, by omega⟩
  simp only [Fin.val_mk,show gainThree (u%27) = gainThree u by unfold gainThree;congr 1 <;>
    split_ifs <;> omega] at hb
  have step (D : ℤ) (hd : 3^r ≡ D [ZMOD (3:ℤ)^3])
      (H : SharpSix 3 (gainThree u) (reducedThree D (u%27:ℕ))) :
      SharpSix 3 (gainThree u) (reducedThree (3^r) u) := by
    apply SharpSix.transfer H ht
    intro i
    exact ((((hd.sub_left (4^i)).mul_right 16).mul_right i).mul hu
      |>.add_right _).mul_left _
  by_cases h : r = 2
  · subst r;exact step 9 (by decide) hb.1
  exact step 0 (Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))) hb.2

theorem reduced_five_order (hr : 2 ≤ r) (v : ℕ) :
    SharpSix 5 (gainFive (2*v)) (reducedFive (5^r) v) := by
  have hv : (v:ℤ) ≡ ((v%25:ℕ):ℤ) [ZMOD (5:ℤ)^2] := by unfold Int.ModEq;omega
  have hd : 5^r ≡ 0 [ZMOD (5:ℤ)^2] := Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ hr)
  have ht : gainFive (2*v) < 2 := by unfold gainFive;split_ifs <;> decide
  have hb := table_quint ⟨v%25,by omega⟩
  simp only [Fin.val_mk,show gainFive (2*(v%25)) = gainFive (2*v) by unfold gainFive;split_ifs <;> omega] at hb
  apply SharpSix.transfer hb ht
  intro i
  exact ((((hd.sub_left (4^i)).mul_right 18).mul_right i).mul hv
    |>.add_right _).mul_left _

theorem row_three_tie (hg : 0 < g) (hs : 3 ≤ s) (hw : w ≤ s)
    (he : s+1 = 3^(2*g)*u) :
    Row s (3^g) 3 w 1 ↔ w ≤ 2*g+2+gainThree u := by
  rw [six_brackets Nat.prime_three gen3 hg hs hw,he]
  have hr : 2 ≤ 2*g := by omega
  exact (SharpSix.scale Nat.prime_three (reduced_three_order hr u)
    (show gainThree u < 3 by unfold gainThree;split_ifs <;> decide)
    (a := 2*g+2) (h := fun i => bracket (3^(2*g)*u) (3^(2*g)) (((2:ℤ)^i)^2))
    (reduce_three hr u)).iff

theorem row_five_tie (hg : 0 < g) (hs : 3 ≤ s) (hw : w ≤ s)
    (he : s+1 = 5^(2*g)*(2*v)) :
    Row s (5^g) 5 w 1 ↔ w ≤ 2*g+1+gainFive (2*v) := by
  have hp : Nat.Prime 5 := by decide
  rw [six_brackets hp gen5 hg hs hw,he]
  have hr : 2 ≤ 2*g := by omega
  exact (SharpSix.scale hp (reduced_five_order hr v)
    (show gainFive (2*v) < 2 by unfold gainFive;split_ifs <;> decide)
    (a := 2*g+1) (h := fun i => bracket (5^(2*g)*(2*v)) (5^(2*g)) (((2:ℤ)^i)^2))
    (reduce_five hr v)).iff

end Detector
