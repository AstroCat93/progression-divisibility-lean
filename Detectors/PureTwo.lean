import Detectors.PureSmall

/-!
# The unit table at two, including its single diagonal correction
-/
namespace Detector
open Finset
variable {s h p x t C f v w z u X : ℕ} {B : ℤ}

theorem tests_rows_diag (hp : p.Prime) (hf : 0 < f) (hc : C.Coprime p) :
    Tests s h (p^f) 1 C (p^w) ↔
      (∀ t, t ≡ C [MOD p^f] → Row s h p w t) ∧
      (∀ z : ℕ, z.Coprime p → z*z ≡ C [MOD p^f] → F s h (z:ZMod (p^w)) = 0) := by
  constructor
  · intro H
    constructor
    · intro t ht
      exact H.row hp (pow_pos hp.pos _) (show t.Coprime (p^f) from ht.gcd_eq.trans (hc.pow_right _))
        (class_unit hf hc ht) (by simpa using ht)
    · exact fun z hz he => H.2 z ((hz.pow_right _).mul_right (hz.pow_right _)) (by simpa using he)
  · rintro ⟨hh,hd⟩
    constructor
    · intro x y hx _ he
      rw [one_mul] at he
      obtain ⟨h1,h2⟩ := Nat.coprime_mul_iff_right.mp hx
      exact pair_of_K h2 (hh _ he _ ((Nat.coprime_pow_right_iff hf _ _).mp h1))
    · intro z hz he
      rw [one_mul] at he
      exact hd z (Nat.Coprime.of_dvd_right (dvd_mul_of_dvd_left
        (dvd_pow (dvd_refl _) hf.ne') _) hz) he

def tableTwo (t : ℕ) := if t%16 = 9 then 6 else rowTwo t

theorem table_two :
    [1,3,5,7,9,11,13,15].map tableTwo = [7,9,8,10,6,9,8,9] := by decide

theorem odd_square_cases (hz : z.Coprime 2) : z*z%16=1 ∨ z*z%16=9 := by
  obtain ⟨i,hi⟩ := odd_sq_eight (Nat.coprime_two_right.mp hz)
  rw [← sq]
  omega

theorem square_total (hz : z.Coprime 2) (s : ℕ) :
    Depth 2 (tableTwo (z*z)) (F s 1 (z:ℤ)) := by
  rw [F,W_one,mul_assoc]
  apply dvd_mul_of_dvd_right
  rcases odd_square_cases hz with h|h
  · have hd : Depth 2 4 ((z:ℤ)^2-1) := by
      rw [depth_cong,← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_pow,Int.natCast_modEq_iff,sq]
      exact h
    exact depth_down (depth_add hd hd) (by unfold tableTwo rowTwo;split_ifs <;> omega)
  · have hd : Depth 2 3 ((z:ℤ)^2-1) := by
      rw [depth_cong,← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_pow,Int.natCast_modEq_iff,sq,Nat.ModEq]
      omega
    rw [tableTwo,if_pos h]
    exact depth_add hd hd

theorem square_nine (hz : z.Coprime 2) (he : z*z%16=9) (s : ℕ) :
    Tight 2 6 (F s 1 (z:ℤ)) := by
  have hd : Tight 2 3 ((z:ℤ)^2-1) := by
    constructor
    · rw [depth_cong,← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_pow,Int.natCast_modEq_iff,sq,Nat.ModEq]
      omega
    · rw [depth_cong,← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_pow,Int.natCast_modEq_iff,sq,Nat.ModEq]
      omega
  have hx : Tight 2 0 ((z:ℤ)^s) := by
    rw [tight_zero,← Nat.cast_pow,Int.natCast_dvd_natCast]
    exact Nat.prime_two.coprime_iff_not_dvd.mp (hz.pow_left _).symm
  rw [F,W_one]
  exact Tight.mul Nat.prime_two (Tight.mul Nat.prime_two hx hd) hd

theorem tests_unit_two (hf : 0 < f) (hc : C.Coprime 2) (hs : Odd s) :
    Tests s 1 (2^f) 1 C (2^w) ↔ ∀ t, t ≡ C [MOD 2^f] → w ≤ tableTwo t := by
  rw [tests_rows_diag Nat.prime_two hf hc]
  constructor
  · rintro ⟨hr,hd⟩ t ht
    unfold tableTwo
    split
    · rename_i he
      have h8 : (t:ZMod 8) = 1 := by
        rw [← Nat.cast_one (R:=ZMod 8),ZMod.natCast_eq_natCast_iff,Nat.ModEq]
        omega
      obtain ⟨z,hz,hz'⟩ := square_of_one_mod8 h8 (max f 4)
      have h4 : z*z%16 = 9 := (show z*z%16=t%16 from
        hz'.of_dvd (pow_dvd_pow _ (le_max_right f 4))).trans he
      exact (square_nine hz h4 s).iff.mp (F_depth.mpr
        (hd z hz ((hz'.of_dvd (pow_dvd_pow _ (le_max_left f 4))).trans ht)))
    exact (row_two hs (class_unit hf hc ht) w).mp (hr t ht)
  · intro h
    constructor
    · intro t ht
      apply (row_two hs (class_unit hf hc ht) w).mpr
      exact (h t ht).trans (by unfold tableTwo rowTwo;split_ifs <;> omega)
    · exact fun z hz he => F_depth.mp (depth_down (square_total hz s) (h _ he))

def compatibleReps (C f v : ℕ) :=
  (range (2^v)).filter fun t => t % (2^(min v f)) = C % (2^(min v f))

theorem reps_mem :
    t ∈ compatibleReps C f v ↔ t < 2^v ∧ t ≡ C [MOD 2^(min v f)] :=
  mem_filter.trans (and_congr mem_range Iff.rfl)

theorem reps_of_cong (he : t ≡ C [MOD 2^f]) (v : ℕ) : t%2^v ∈ compatibleReps C f v :=
  reps_mem.mpr ⟨Nat.mod_lt _ (by positivity),
    ((show t%2^v ≡ t [MOD 2^v] from Nat.mod_mod _ _).of_dvd
      (pow_dvd_pow _ (min_le_left _ _))).trans
      (he.of_dvd (pow_dvd_pow _ (min_le_right _ _)))⟩

theorem reps_nonempty (C f v : ℕ) : (compatibleReps C f v).Nonempty :=
  ⟨_,reps_of_cong (Nat.ModEq.refl _) _⟩

def twoClass (C f : ℕ) := ((compatibleReps C f 4).inf' (reps_nonempty C f 4) tableTwo)

theorem two_class_iff :
    w ≤ twoClass C f ↔ ∀ t, t ≡ C [MOD 2^f] → w ≤ tableTwo t := by
  have hm (x y : ℕ) (he : x ≡ y [MOD 2^4]) : tableTwo x = tableTwo y := by
    have h16 : x%16 = y%16 := he
    have h8 : x%8 = y%8 := he.of_dvd (by decide)
    unfold tableTwo rowTwo
    rw [h16,h8]
  rw [twoClass,le_inf'_iff]
  constructor
  · intro h t ht
    rw [← hm (t % 2^4) t (Nat.mod_mod _ _)]
    exact h _ (reps_of_cong ht _)
  · intro h t ht
    have hh := (reps_mem.mp ht).2
    rcases le_total f 4 with hl|hl
    · rw [min_eq_right hl] at hh
      exact h _ hh
    · rw [min_eq_left hl] at hh
      rw [hm _ _ hh]
      exact h _ (Nat.ModEq.refl _)

theorem unit_two (hf : 0 < f) (hc : C.Coprime 2)
    (hb : (C:ℤ) ≡ B [ZMOD ((2^f:ℕ):ℤ)]) (hs : Odd s) (X : ℕ) :
    padicValNat 2 (g s (2^f) B X) = twoClass C f - cost 2 s := by
  have hb' : ((2^0*C:ℕ):ℤ) ≡ B [ZMOD ((2^(0+f):ℕ):ℤ)] := by simpa using hb
  have hh (w : ℕ) : Tests s (2^0) (2^f) 1 C (2^w) ↔ w ≤ twoClass C f := by
    rw [pow_zero,tests_unit_two hf hc hs,two_class_iff]
  simpa only [zero_add] using pure_order_of_tests Nat.prime_two hf hc hb' hs hh X

end Detector
