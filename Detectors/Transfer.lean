import Detectors.Minus

/-!
# Local transfer of normalized divisibility

The second test weight is arbitrary in the progression 10,14,18,...
The formulas preserve the global diagonal constraint, without assuming
that every admissible product has a square root.
-/
namespace Detector
variable {a p o C s g x y z t u w e : ℕ}

theorem critical_row (hs : 0 < s) (ht : t.Coprime 2) (ht' : (t:ZMod 8) = 1)
    (H : Row s 2 2 w t) : 2*((t:ZMod (2^w))-1) = 0 := by
  have h := H 1 (by decide)
  rw [Nat.cast_one] at h
  exact zero_2_change (mod8_plus ht') ((critical_one_iff hs
    (Nat.coprime_two_right.mp ht).natCast).mp h)

theorem critical_bound (hs : s%4 = 1) (ht : t.Coprime 2) (ht' : (t:ZMod 8) = 1)
    (H : Row s 2 2 w t) : w ≤ 7 := by
  by_contra he
  have h8 := H.down (show 8 ≤ w by omega)
  have hd := critical_row (by omega) ht ht' h8
  have h := h8 3 (by decide)
  rw [Nat.cast_ofNat,critical_change (by omega)
    (show Odd (3:ZMod 256) from ⟨1,by ring⟩) (Nat.coprime_two_right.mp ht).natCast hd,
    critical_obstruction hs] at h
  exact (by decide : (128 : ZMod 256) ≠ 0) h

theorem dyadic_pair (hg : 0 < g) (he : 0 < e) (hs : 3 ≤ s) (ho : Odd s)
    (hu : 3 ≤ u) (huo : Odd u) (hu4 : u%4 = 1 ∨ g ≠ 1 ∨ e ≤ 4)
    (hx : x.Coprime 2) (hy : y.Coprime 2)
    (H : Row 1 (2^g) 2 (1+e) (x*y)) (J : Row u (2^g) 2 (3+e) (x*y)) :
    P s (2^g) (x:ZMod (2^(3+e))) y = 0 := by
  have ht := Nat.coprime_mul_iff_left.mpr ⟨hx,hy⟩
  have hsign := pair16_sign hg hu ht (J.down (by omega))
  by_cases he1 : e = 1
  · have ht16 := J.down (show 4 ≤ 3+e by omega)
    have hk := ht16 x hx
    have hP := pair_of_K (hx.pow_right 4) hk
    rw [pair16 hg hu hx hy] at hP
    rw [he1,pair16 hg hs hx hy]
    exact hP
  rcases hsign with hsign | hsign
  · by_cases hg1 : g = 1
    · subst g
      rw [pow_one] at J ⊢
      have hw : 3+e ≤ 7 := by
        rcases hu4 with h | h | h
        · exact critical_bound h ht hsign J
        · contradiction
        · omega
      apply pair_of_K (hx.pow_right _)
      rw [critical_change (by omega) (Nat.coprime_two_right.mp hx).natCast
        (Nat.coprime_two_right.mp ht).natCast (critical_row (by omega) ht hsign J)]
      exact critical_seven ho hx hw
    · exact (first_plus (by omega : 2 ≤ g) hsign (H.down (by omega))).elim
  · exact (minus_bound hg hu huo ht hsign (J.down (by omega))).elim

theorem dyadic_diag (hg : 0 < g) (he : 0 < e) (hs : 3 ≤ s) (hu : 3 ≤ u)
    (hz : z.Coprime 2)
    (H : F 1 (2^g) (z : ZMod (2^(1+e))) = 0)
    (J : F u (2^g) (z : ZMod (2^(3+e))) = 0) :
    F s (2^g) (z : ZMod (2^(3+e))) = 0 := by
  by_cases hg1 : g = 1
  · subst g
    rw [pow_one] at J ⊢
    rw [critical_diag (by omega) (Nat.coprime_two_right.mp hz).natCast] at J ⊢
    exact J
  · exact (first_no_diag (by omega : 2 ≤ g) hz
      (F_map (pow_dvd_pow 2 (show 2 ≤ 1+e by omega)) H)).elim

theorem split_coprime {w : ℕ} (hw : 0 < w) (hx : x.Coprime (a*p^w)) :
    x.Coprime a ∧ x.Coprime p := by
  obtain ⟨h1,h2⟩ := Nat.coprime_mul_iff_right.mp hx
  exact ⟨h1,(Nat.coprime_pow_right_iff hw _ _).mp h2⟩

theorem dyadic_transfer (he : 0 < e) (ha : 0 < a) (hs : 3 ≤ s) (ho : Odd s)
    (hu : 3 ≤ u) (huo : Odd u) (hu4 : u%4 = 1 ∨ g ≠ 1 ∨ e ≤ 4)
    (H : Tests 1 (2^g) a o C (2^(1+e))) (J : Tests u (2^g) a o C (2^(3+e))) :
    Tests s (2^g) a o C (2^(3+e)) := by
  by_cases hg : g = 0
  · rw [hg,pow_zero] at J ⊢
    exact (J.two_first huo).of_first ho
  have hw : 0 < 3+e := by omega
  constructor
  · intro x y hx hy hxy
    obtain ⟨hxa,hx2⟩ := split_coprime hw hx
    obtain ⟨hya,hy2⟩ := split_coprime hw hy
    have hta := Nat.coprime_mul_iff_left.mpr ⟨hxa,hya⟩
    have ht2 := Nat.coprime_mul_iff_left.mpr ⟨hx2,hy2⟩
    exact dyadic_pair (by omega) he hs ho hu huo hu4 hx2 hy2
      (H.row Nat.prime_two ha hta ht2 hxy) (J.row Nat.prime_two ha hta ht2 hxy)
  · intro z hz hzz
    obtain ⟨hza,hz2⟩ := split_coprime hw hz
    exact dyadic_diag (by omega) he hs hu hz2
      (H.2 z (hza.mul_right (hz2.pow_right _)) hzz) (J.2 z hz hzz)

theorem odd_transfer (hp : p.Prime) (h2 : p ≠ 2) (ha : 0 < a)
    (hw : 0 < w) (hw3 : p = 3 → 2 ≤ w) (hs : 3 ≤ s) (ho : Odd s)
    (hu : 3 ≤ u) (H : Tests 1 (p^g) a o C (p^w)) (J : Tests u (p^g) a o C (p^w)) :
    Tests s (p^g) a o C (p^w) := by
  by_cases hg : g = 0
  · rw [hg,pow_zero] at H ⊢
    exact H.of_first ho
  apply Tests.of_odd (hp.odd_of_ne_two h2).pow
  intro x y hx hy hxy
  apply pair_of_K (Nat.coprime_mul_iff_right.mp hx).2
  obtain ⟨hxa,hxp⟩ := split_coprime hw hx
  obtain ⟨hya,hyp⟩ := split_coprime hw hy
  have hta := Nat.coprime_mul_iff_left.mpr ⟨hxa,hya⟩
  have htp := Nat.coprime_mul_iff_left.mpr ⟨hxp,hyp⟩
  have h1 := H.row hp ha hta htp hxy
  by_cases h3 : p = 3
  · subst p
    exact three_row_transfer (by omega) htp hs hu (hw3 rfl) h1 (J.row hp ha hta htp hxy) _ hxp
  · have h5 : 5 ≤ p := by
      have h := hp.two_le
      have h4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
      omega
    exact large_row_transfer hp h5 (by omega) htp ho h1 _ hxp

end Detector
