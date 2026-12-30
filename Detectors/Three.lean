import Detectors.Large

/-!
# The first two thresholds at three

The distinction between g=1 and g≥2 already occurs modulo nine.
The argument keeps the product fixed. Later changes of product require
a separate lift in the reduced progression.
-/
namespace Detector

variable {g s t u x : ℕ}

theorem pow_unit {p : ℕ} (hx : x.Coprime p) (w : ℕ) :
    (x : ZMod (p^w))^(p^w).totient = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod (p^w)), ZMod.natCast_eq_natCast_iff]
  exact Nat.ModEq.pow_totient (hx.pow_right w)

private def probe {R : Type*} [CommRing R] (n x T : R) :=
  (1-3*n)*((1+n^2*T^2)*(x^4+x^2*T)-n*(x^2*T^2+x^4*T)) + 2*(x^6+T^3)

private theorem scale {w : ℕ} (hw : w ≤ 3) (x T : ZMod (3^w)) :
    probe ((3 : ZMod (3^w))^g) x T = (1-3)*K 1 (3^g) x T := by
  rw [K_first, sigma_small Nat.prime_three 3 g (pow_dvd_pow _ hw)]
  have hm := sigma_geom (R := ZMod (3^w)) Nat.prime_three 1 g
  simp only [Nat.cast_ofNat,Nat.cast_pow,pow_one] at hm ⊢
  unfold probe
  linear_combination -((1+((3:ZMod (3^w))^g)^2*T^2)*(x^4+x^2*T)-
    (3:ZMod (3^w))^g*(x^2*T^2+x^4*T))*hm

private theorem rule27 : ∀ n T : ZMod 27, n^3 = 0 → T^18 = 1 →
    probe n 1 T = 0 → probe n 2 T = 0 → probe n 4 T = 0 → False := by decide

theorem first_three_bound (hg : 0 < g) (ht : t.Coprime 3) :
    ¬ Row 1 (3^g) 3 3 t := by
  intro H
  have hn : ((3 : ZMod 27)^g)^3 = 0 := by
    rw [← pow_mul, ← Nat.cast_ofNat (n := 3), ← Nat.cast_pow, cast_zero_iff]
    exact pow_dvd_pow 3 (show 3 ≤ g*3 by omega)
  have h (x : ℕ) (hx : x.Coprime 3) : probe ((3 : ZMod 27)^g) x t = 0 := by
    rw [scale (w := 3) le_rfl, H x hx, mul_zero]
  have ht' : (t : ZMod 27)^18 = 1 := by
    have H' := pow_unit ht 3
    rwa [show (3^3 : ℕ).totient = 18 by decide] at H'
  exact rule27 _ _ hn ht' (h 1 (by decide)) (h 2 (by decide)) (h 4 (by decide))

theorem pow_zero_mod {p i w : ℕ} (hi : w ≤ i) : (p : ZMod (p^w))^i = 0 := by
  rw [← Nat.cast_pow, cast_zero_iff]
  exact pow_dvd_pow _ hi

theorem three_sq (hg : 0 < g) : ((3 : ZMod 9)^g)^2 = 0 := by
  rw [← pow_mul]
  exact pow_zero_mod (p := 3) (w := 2) (by omega)

theorem first_three_at_nine (hg : 0 < g) (ht : t.Coprime 3) :
    Row 1 (3^g) 3 2 t ↔
      (g = 1 ∧ (t : ZMod 9) = 1) ∨ (2 ≤ g ∧ (t : ZMod 9) = 4) := by
  have hn : (3 : ZMod 9)^g = if g = 1 then 3 else 0 := by
    split
    · rename_i h; rw [h,pow_one]
    · exact pow_zero_mod (p := 3) (w := 2) (by omega)
  have ht' : (t : ZMod 9)^6 = 1 := by
    have H' := pow_unit ht 2
    rwa [show (3^2 : ℕ).totient = 6 by decide] at H'
  constructor
  · intro H
    have h (x : ℕ) (hx : x.Coprime 3) :
        probe (if g = 1 then 3 else 0 : ZMod 9) x t = 0 := by
      rw [← hn,scale (w := 2) (by decide),H x hx,mul_zero]
    by_cases h1 : g = 1
    · left
      refine ⟨h1,?_⟩
      simp only [if_pos h1] at h
      exact (show ∀ T : ZMod 9, T^6 = 1 → probe 3 1 T = 0 → probe 3 2 T = 0 → T = 1
        by decide) _ ht' (h 1 (by decide)) (h 2 (by decide))
    · right
      refine ⟨by omega,?_⟩
      simp only [if_neg h1] at h
      exact (show ∀ T : ZMod 9, T^6 = 1 → probe 0 1 T = 0 → probe 0 2 T = 0 → T = 4
        by decide) _ ht' (h 1 (by decide)) (h 2 (by decide))
  · intro H x hx
    have hu : IsUnit (1-3 : ZMod 9) := by
      rw [show (1-3 : ZMod 9) = (7 : ℕ) by decide]
      exact (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
    have hx' : (x : ZMod 9)^6 = 1 := by
      have H' := pow_unit hx 2
      rwa [show (3^2 : ℕ).totient = 6 by decide] at H'
    apply hu.mul_right_inj.mp
    rw [← scale (w := 2) (by decide), mul_zero, hn]
    rcases H with ⟨h,h'⟩ | ⟨h,h'⟩
    · rw [if_pos h,h']
      exact (show ∀ x : ZMod 9, x^6 = 1 → probe 3 x 1 = 0 by decide) _ hx'
    · rw [if_neg (by omega : g ≠ 1),h']
      exact (show ∀ x : ZMod 9, x^6 = 1 → probe 0 x 4 = 0 by decide) _ hx'

theorem three_high_at_one (hg : 0 < g) (hs : 3 ≤ s) (ht : (t : ZMod 9) = 1) :
    Row s (3^g) 3 2 t := by
  intro x hx
  rw [K_high Nat.prime_three hg hs (by omega),Nat.cast_ofNat,three_sq hg,ht]
  have hx' : (x : ZMod 9)^6 = 1 := by
    have H' := pow_unit hx 2
    rwa [show (3^2 : ℕ).totient = 6 by decide] at H'
  have hz : ((x : ZMod 9)^2-1)^2 = 0 :=
    (show ∀ x : ZMod 9, x^6 = 1 → (x^2-1)^2 = 0 by decide) _ hx'
  obtain ⟨u,hu⟩ := sub_one_dvd_pow_sub_one ((x : ZMod 9)^2) (s+1)
  have he : ((x : ZMod 9)^2-1)*(((x : ZMod 9)^2)^(s+1)-1) = 0 := by
    rw [hu, ← mul_assoc, ← sq, hz,zero_mul]
  linear_combination -he

theorem three_at_four (hg : 0 < g) (hs : 3 ≤ s) (ht : (t : ZMod 9) = 4) :
    ¬ Row s (3^g) 3 2 t := by
  intro H
  have h := H 1 (by decide)
  rw [K_high Nat.prime_three hg hs (by omega),Nat.cast_ofNat,three_sq hg,ht,Nat.cast_one] at h
  have hz : (4 : ZMod 9)^s * (1-4^2) = 0 := by linear_combination h
  have hu : IsUnit (4 : ZMod 9) := (ZMod.isUnit_iff_coprime 4 9).mpr (by decide)
  exact (by decide : (1-4^2 : ZMod 9) ≠ 0)
    ((hu.pow s).mul_right_inj.mp (hz.trans (mul_zero _).symm))

theorem three_row_transfer (hg : 0 < g) (ht : t.Coprime 3)
    (hs : 3 ≤ s) (hu : 3 ≤ u) {w : ℕ} (hw : 2 ≤ w)
    (H : Row 1 (3^g) 3 w t) (J : Row u (3^g) 3 w t) : Row s (3^g) 3 w t := by
  have hw2 : w = 2 := by
    by_contra he
    exact first_three_bound hg ht (H.down (by omega))
  subst w
  rcases (first_three_at_nine hg ht).mp H with ⟨_,he⟩ | ⟨_,he⟩
  · exact three_high_at_one hg hs he
  · exact (three_at_four hg hu he J).elim

end Detector
