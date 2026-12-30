import Detectors.Three
import Detectors.Critical

/-!
# Low dyadic thresholds at positive input order

The finite reductions below are small identities in residue rings. No
range of unbounded indices or exponents is truncated experimentally.
-/
namespace Detector
variable {Q s g x y t u w : ℕ}

theorem two_sigma_one (g Q : ℕ) :
    (sigma 1 (2^g) : ZMod Q) = 2*(2:ZMod Q)^g - 1 := by
  have h := sigma_geom (R := ZMod Q) Nat.prime_two 1 g
  simp only [Nat.cast_ofNat,pow_one] at h
  linear_combination -h

theorem two_sigma_three (hg : 0 < g) (hd : Q ∣ 32) :
    (sigma 3 (2^g) : ZMod Q) = 9 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  rw [sigma_succ Nat.prime_two,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_pow,
    Nat.cast_ofNat]
  have hz : (64 : ZMod Q) = 0 :=
    (by
      simpa only [Nat.cast_ofNat] using
        (cast_zero_iff Q 64).mpr (hd.trans (by decide : 32 ∣ 64)))
  rcases Nat.eq_zero_or_pos i with h | h
  · rw [h,pow_zero,show sigma 3 1 = 1 by decide,Nat.cast_one]
    ring
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [sigma_succ Nat.prime_two,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_pow,
      Nat.cast_ofNat]
    linear_combination (sigma 3 (2^k) : ZMod Q)*hz

theorem W_three (hg : 0 < g) (hd : Q ∣ 32) (x y : ZMod Q) :
    W 3 (2^g) x y =
      9*x^3 - ((2 : ZMod Q)^g)^2*(2*2^g-1)*x^3*y^2 - x^5 + ((2 : ZMod Q)^g)^2*9*x^5*y^2 := by
  rw [W,moment_zero,moment_s2 (by decide),moment_zero,moment_shift,
    Nat.cast_mul,Nat.cast_mul,two_sigma_three hg hd,two_sigma_one,
    sigma_small Nat.prime_two 5 g hd]
  push_cast
  ring

theorem two_four (hx : x.Coprime 2) : (x : ZMod 16)^4 = 1 := by
  have h := pow_unit hx 4
  rw [show (2^4:ℕ).totient = 8 by decide] at h
  exact (show ∀ z : ZMod 16, z^8 = 1 → z^4 = 1 by decide) _ h

theorem W16_three (hg : 0 < g) (hx : x.Coprime 2) (hy : y.Coprime 2) :
    W 3 (2^g) (x : ZMod 16) y = 1-(x : ZMod 16)^2 + if g = 1 then 0 else 8 := by
  rw [W_three hg (by decide)]
  by_cases h : g = 1
  · rw [if_pos h, h]
    exact (show ∀ x y : ZMod 16, x^4 = 1 → y^4 = 1 →
      9*x^3 - (2^1)^2*(2*2^1-1)*x^3*y^2 - x^5 + (2^1)^2*9*x^5*y^2 = 1-x^2+0 by
        decide) _ _ (two_four hx) (two_four hy)
  · have hz : ((2 : ZMod 16)^g)^2 = 0 := by
      rw [← pow_mul]; exact pow_zero_mod (p := 2) (w := 4) (by omega)
    rw [if_neg h,hz,zero_mul,zero_mul,zero_mul,zero_mul,zero_mul,zero_mul]
    exact (show ∀ x : ZMod 16, x^4 = 1 → 9*x^3-0-x^5+0 = 1-x^2+8 by decide) _ (two_four hx)

theorem W16_high (hg : 0 < g) (hs : 4 ≤ s) (hx : x.Coprime 2) (y : ℕ) :
    W s (2^g) (x : ZMod 16) y = 1-(x : ZMod 16)^2 := by
  rw [W_high (w := 4) Nat.prime_two hg (by omega) hs]
  obtain ⟨z,hz⟩ := odd_sq_cast (R := ZMod 16) hx
  have he : Even ((2 : ZMod 16)^g) := even_two_pow hg
  have hodd := ((Nat.coprime_two_right.mp hx).natCast (R := ZMod 16)).pow (n := s)
  have hu : Odd ((x:ZMod 16)^s*(1-(((2:ℕ):ZMod 16)^g)^2*(y:ZMod 16)^2)) := by
    rw [Nat.cast_ofNat]
    exact hodd.mul (odd_one.sub_even ((he.pow_of_ne_zero (by decide : 2 ≠ 0)).mul_right _))
  obtain ⟨c,hc⟩ := hu
  have h0 : (16:ZMod 16) = 0 := by decide
  rw [mul_right_comm, hc, hz]
  linear_combination -c*z*h0

theorem pair16 (hg : 0 < g) (hs : 3 ≤ s) (hx : x.Coprime 2) (hy : y.Coprime 2) :
    P s (2^g) (x : ZMod 16) y = 1-((x : ZMod 16)*y)^2 := by
  have hxy : (1-(x:ZMod 16)^2) + (1-(y:ZMod 16)^2) = 1-((x:ZMod 16)*y)^2 :=
    (show ∀ a b : ZMod 16, a^4 = 1 → b^4 = 1 →
      (1-a^2)+(1-b^2) = 1-(a*b)^2 by decide) _ _ (two_four hx) (two_four hy)
  rw [P]
  rcases Nat.eq_or_lt_of_le hs with he | he
  · rw [← he,W16_three hg hx hy,W16_three hg hy hx,← hxy]
    split
    · ring
    · have hz : (16 : ZMod 16) = 0 := by decide
      linear_combination hz
  · rw [W16_high hg he hx,W16_high hg he hy, hxy]

theorem first_no_diag (hg : 2 ≤ g) (hx : x.Coprime 2) :
    F 1 (2^g) (x:ZMod 4) ≠ 0 := by
  rw [F,W_first,two_sigma_one,two_sigma_three (by omega) (by decide),
    Nat.cast_pow, Nat.cast_ofNat,show (2:ZMod 4)^g = 0 from pow_zero_mod (p := 2) (w := 2) hg]
  have hu := pow_unit hx 2
  rw [show (2^2:ℕ).totient = 2 by decide] at hu
  exact (show ∀ x : ZMod 4, x^2 = 1 →
    (2*0-1)*x*(1-0*x^2+0^2*x^2*x^2)-9*x^3 ≠ 0 by decide) _ hu

theorem first_plus (hg : 2 ≤ g) (ht : (t:ZMod 8) = 1) :
    ¬ Row 1 (2^g) 2 3 t := by
  intro H
  have h := H 1 (by decide)
  rw [K_first,two_sigma_one,two_sigma_three (by omega) (by decide),Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one,ht] at h
  rcases Nat.eq_or_lt_of_le hg with he | he
  · rw [← he] at h
    exact (by decide : (2*(2:ZMod 8)^2-1)*((1+(2^2)^2*1^2)*(1^4+1^2*1) -
      2^2*(1^2*1^2+1^4*1)) - 9*(1^6+1^3) ≠ 0) h
  · have hz : (2:ZMod 8)^g = 0 := pow_zero_mod (p := 2) (w := 3) (by omega)
    rw [hz] at h
    exact (by decide : (2*(0:ZMod 8)-1)*((1+0^2*1^2)*(1^4+1^2*1) -
      0*(1^2*1^2+1^4*1)) - 9*(1^6+1^3) ≠ 0) h

theorem pair16_sign (hg : 0 < g) (hs : 3 ≤ s) (ht : t.Coprime 2)
    (H : Row s (2^g) 2 4 t) : (t : ZMod 8) = 1 ∨ (t : ZMod 8) = 7 := by
  have h := H 1 (by decide)
  rw [Nat.cast_one,← one_mul (t:ZMod (2^4)), K_eq, one_pow, one_mul] at h
  have hh := pair16 hg hs (Nat.coprime_one_left 2) ht
  rw [Nat.cast_one,one_mul] at hh
  have he : (t:ZMod 16)^2 = 1 := (sub_eq_zero.mp (hh.symm.trans h)).symm
  have hr := (show ∀ T : ZMod 16, T^2 = 1 →
    ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8) T = 1 ∨
      ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8) T = 7 by decide) _ he
  simpa only [map_natCast] using hr

end Detector
