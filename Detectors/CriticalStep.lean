import Detectors.Transfer
import Detectors.SquareLift

/-!
# Exact critical thresholds at two

Depth is expressed by congruences, avoiding an artificial finite valuation
for zero when C = 1.
-/
namespace Detector

variable {C f s t w a o : ℕ}

theorem tests_two_at (hf : 0 < f) (hc : C.Coprime 2)
    (H : Tests s 2 (2^f) 1 C (2^w)) (ht : t ≡ C [MOD 2^f]) :
    Row s 2 2 w t := by
  have hta : t.Coprime (2^f) := ht.gcd_eq.trans (hc.pow_right _)
  have ht2 := (Nat.coprime_pow_right_iff hf _ _).mp hta
  exact H.row Nat.prime_two (by positivity) hta ht2 (by simpa using ht)

theorem diag_two_at (hs : 0 < s) (H : Tests s 2 (2^f) 1 C (2^w))
    (ht : t ≡ C [MOD 2^f]) (ht' : (t:ZMod 8) = 1) : t ≡ 1 [MOD 2^w] := by
  obtain ⟨z,hz,he⟩ := square_of_one_mod8 ht' (max f w)
  have hf := he.of_dvd (pow_dvd_pow 2 (le_max_left f w))
  have hw := he.of_dvd (pow_dvd_pow 2 (le_max_right f w))
  have hd := H.2 z ((hz.pow_right f).mul_right (hz.pow_right w))
    (by simpa using hf.trans ht)
  rw [critical_diag hs (Nat.coprime_two_right.mp hz).natCast] at hd
  apply hw.symm.trans
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, ← sq, hd]

theorem critical_depth (hs : 0 < s) (hf : 3 ≤ f) (hc : (C:ZMod 8) = 1)
    (H : Tests s 2 (2^f) 1 C (2^w)) : w ≤ f ∧ C ≡ 1 [MOD 2^w] := by
  have h0 := diag_two_at hs H (Nat.ModEq.refl _) hc
  have h1 : C+2^f ≡ C [MOD 2^f] := by simp [Nat.ModEq,Nat.add_mod]
  have h8 : ((C+2^f:ℕ):ZMod 8) = 1 :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (h1.of_dvd (pow_dvd_pow 2 hf))).trans hc
  exact ⟨two_powers_gap Nat.prime_two h0 (diag_two_at hs H h1 h8), h0⟩

theorem critical_suffices (hs : Odd s) (hf : 0 < f) (hw : w ≤ f)
    (hc : C ≡ 1 [MOD 2^w]) (hc' : w ≤ 7 ∨ s%4 = 3 ∧ w ≤ 8) :
    Tests s 2 (2^f) 1 C (2^w) := by
  constructor
  · intro x y hx _ he
    rw [one_mul] at he
    obtain ⟨hxa,hxw⟩ := Nat.coprime_mul_iff_right.mp hx
    have hx2 := (Nat.coprime_pow_right_iff hf _ _).mp hxa
    apply pair_of_K hxw
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((he.of_dvd (pow_dvd_pow 2 hw)).trans hc), Nat.cast_one]
    exact hc'.elim (critical_seven hs hx2) (fun h => critical_eight h.1 hx2 h.2)
  · intro z hz he
    have hz2 := (Nat.coprime_pow_right_iff hf _ _).mp (Nat.coprime_mul_iff_right.mp hz).1
    rw [one_mul] at he
    rw [critical_diag hs.pos (Nat.coprime_two_right.mp hz2).natCast, sq,
      ← Nat.cast_mul, (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        ((he.of_dvd (pow_dvd_pow 2 hw)).trans hc), Nat.cast_one]

theorem critical_step (hs : Odd s) (hs' : s%4 = 1 ∨ s = 3)
    (hf : 3 ≤ f) (hc : (C:ZMod 8) = 1) (hu : C.Coprime 2) :
    Tests s 2 (2^f) 1 C (2^w) ↔
      w ≤ f ∧ C ≡ 1 [MOD 2^w] ∧ w ≤ if s = 3 then 8 else 7 := by
  constructor
  · intro H
    obtain ⟨hw,he⟩ := critical_depth hs.pos hf hc H
    have h := tests_two_at (by omega) hu H (Nat.ModEq.refl _)
    refine ⟨hw,he,?_⟩
    split
    · rename_i h3
      subst s
      by_contra hn
      have h9 := h.down (show 9 ≤ w by omega)
      have hd := critical_row (by decide) hu hc h9
      have h3 := h9 3 (by decide)
      rw [Nat.cast_ofNat,critical_change (by decide)
        (show Odd (3:ZMod 512) from ⟨1,by ring⟩) (Nat.coprime_two_right.mp hu).natCast hd,
        critical_three_obstruction] at h3
      exact (by decide : (256:ZMod 512) ≠ 0) h3
    · exact critical_bound (by omega) hu hc h
  · rintro ⟨hw,he,hb⟩
    apply critical_suffices hs (by omega) hw he
    split at hb <;> omega

/-- A strong test at a positive input order forces the product class at two
to have a local root. The assertion concerns this prime alone. -/
theorem critical_forced (hs : 3 ≤ s) (ho : Odd s) (hw : 5 ≤ w)
    (hf : 0 < f) (hu : C.Coprime 2) (H : Tests s 2 (2^f) 1 C (2^w)) :
    w ≤ f ∧ C ≡ 1 [MOD 2^w] := by
  have aux (t : ℕ) (ht : t ≡ C [MOD 2^f]) : t ≡ 1 [MOD 2^w] := by
    have J := tests_two_at hf hu H ht
    have hta : t.Coprime (2^f) := ht.gcd_eq.trans (hu.pow_right _)
    have htu := (Nat.coprime_pow_right_iff hf _ _).mp hta
    have J' : Row s (2^1) 2 w t := by simpa using J
    rcases pair16_sign (by decide : 0 < 1) hs htu (J'.down (by omega)) with h | h
    · exact diag_two_at (by omega) H ht h
    · exact (minus_bound (by decide : 0 < 1) hs ho htu h (J'.down hw)).elim
  have h0 := aux C (Nat.ModEq.refl _)
  have h1 := aux (C+2^f) (by simp [Nat.ModEq,Nat.add_mod])
  exact ⟨two_powers_gap Nat.prime_two h0 h1,h0⟩

end Detector
