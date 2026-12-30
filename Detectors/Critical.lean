import Detectors.Units

/-!
# The critical local factor h = 2

All congruences are identities in the actual ring modulo 2^w. In particular,
the product perturbation gains a factor of two, while the diagonal does not.
-/
namespace Detector

variable {R : Type*} [CommRing R] {x z t : ℕ} {s w : ℕ}

theorem W_two (s : ℕ) (x y : R) :
    W s 2 x y = x^s * (x^2-1) * (4*y^2-1) + (2*x)^s * (4*x^2-1) * (y^2-1) := by
  rw [W_prime _ Nat.prime_two,Nat.cast_ofNat]
  ring

theorem F_two (s : ℕ) (z : R) :
    F s 2 z = (1+2^s)*z^s*(z^2-1)*(4*z^2-1) := by
  rw [F,W_two]
  ring

theorem K_two (s : ℕ) (x T : R) :
    K s 2 x T = ((1+2^s)+4*(1+2^s)*T^2)*(x^(2*s+2)+x^2*T^s) -
      (4+2^s)*(x^(2*s)*T^2+x^4*T^s) - (1+4*2^s)*(x^(2*s+4)+T^(s+2)) := by
  simp only [K, moment_prime _ _ Nat.prime_two, Nat.cast_add, Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem K_two_one (s : ℕ) (T : R) : K s 2 1 T = 3*(T^2-1)*(T^s+2^s) := by
  rw [K_two]
  ring

theorem K_two_fixed (s : ℕ) (hs : 0 < s) (x : R) :
    K s 2 x 1 = (x^2-1)*((4+2^s)*x^2*((x^2)^(s-1)-1) -
      (1+4*2^s)*((x^2)^(s+1)-1)) := by
  rw [K_two]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

theorem even_two_pow {s : ℕ} (hs : 0 < s) : Even ((2 : R)^s) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [pow_succ']
  exact even_two.mul_right _

theorem critical_change (hs : 0 < s) {x T : R} (hx : Odd x) (ht : Odd T)
    (hd : 2*(T-1) = 0) : K s 2 x T = K s 2 x 1 := by
  have ht2 : T^2 = 1 := by
    obtain ⟨u,hu⟩ := ht.add_odd (show Odd (1 : R) from odd_one)
    apply sub_eq_zero.mp
    calc
      T^2-1 = (T-1)*(T+1) := by ring
      _ = 0 := by rw [hu]; linear_combination u*hd
  have he : Even (((1+(2:R)^s) + 4*(1+2^s))*x^2 - (4+2^s)*x^4 - (1+4*2^s)) := by
    have h4 : Even (4:R) := ⟨2,by ring⟩
    have h2 := even_two_pow (R := R) hs
    have h1 : Odd ((1 : R)+2^s) := odd_one.add_even h2
    exact ((((h1.add_even (h4.mul_right _)).mul hx.pow).sub_even
      ((h4.add h2).mul_right _)).sub_odd (odd_one.add_even (h4.mul_right _)))
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := sub_one_dvd_pow_sub_one T s
  rw [K_two,K_two,pow_add T s 2,ht2]
  calc
    _ = K s 2 x 1 + (T^s-1)*(((1+(2:R)^s)+4*(1+2^s))*x^2 -
        (4+2^s)*x^4 - (1+4*2^s)) := by rw [K_two]; ring
    _ = _ := by rw [K_two,ha,hb]; linear_combination a*b*hd

theorem critical_diag (hs : 0 < s) {z : ZMod (2^w)} (hz : Odd z) :
    F s 2 z = 0 ↔ z^2 = 1 := by
  rw [F_two]
  have h1 := odd_unit (odd_one.add_even (even_two_pow (R := ZMod (2^w)) hs))
  have h2 := (odd_unit hz).pow s
  have h3 := odd_unit (((show Even (4:ZMod (2^w)) from ⟨2, by ring⟩).mul_right (z^2)).sub_odd
    (show Odd (1:ZMod (2^w)) from odd_one))
  constructor
  · intro h
    have he := h3.mul_left_inj.mp (h.trans (zero_mul _).symm)
    exact sub_eq_zero.mp ((h1.mul h2).mul_right_inj.mp (he.trans (mul_zero _).symm))
  · intro h
    rw [h,sub_self,mul_zero,zero_mul]

theorem critical_one_iff (hs : 0 < s) {T : ZMod (2^w)} (ht : Odd T) :
    K s 2 1 T = 0 ↔ T^2 = 1 := by
  rw [K_two_one]
  have hu := odd_unit ((ht.pow (n := s)).add_even (even_two_pow (R := ZMod (2^w)) hs))
  have h3 := odd_unit (w := w) (show Odd (3:ZMod (2^w)) from ⟨1,by ring⟩)
  constructor
  · intro h
    have he := hu.mul_left_inj.mp (h.trans (zero_mul _).symm)
    exact sub_eq_zero.mp (h3.mul_right_inj.mp (he.trans (mul_zero _).symm))
  · intro h
    rw [h,sub_self,mul_zero,zero_mul]

theorem odd_sq_eight {x : ℕ} (hx : Odd x) :
    ∃ z : ℕ, x^2 = 1+8*z := by
  obtain ⟨a,rfl⟩ := hx
  rcases Nat.even_or_odd a with ⟨i,hi⟩ | ⟨i,hi⟩
  · exact ⟨2*i^2+i,by rw [hi]; ring⟩
  · exact ⟨2*i^2+3*i+1,by rw [hi]; ring⟩

theorem odd_sq_cast {x : ℕ} (hx : x.Coprime 2) :
    ∃ z : R, (x:R)^2 = 1+8*z := by
  obtain ⟨z,hz⟩ := odd_sq_eight (Nat.coprime_two_right.mp hx)
  refine ⟨z,?_⟩
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (Nat.cast : ℕ → R) hz

theorem even_exponent_gain {a : R} (ha : ∃ z : R, a = 1+8*z)
    {n : ℕ} (hn : Even n) : ∃ z : R, a^n-1 = 16*z := by
  obtain ⟨b,rfl⟩ := ha
  obtain ⟨i,rfl⟩ := hn
  obtain ⟨c,hc⟩ := sub_one_dvd_pow_sub_one (((1:R)+8*b)^2) i
  rw [← two_mul, pow_mul, hc]
  exact ⟨(b+4*b^2)*c,by ring⟩

theorem fourth_exponent_gain {a : R} (ha : ∃ z : R, a = 1+8*z)
    {n : ℕ} (hn : 4 ∣ n) : ∃ z : R, a^n-1 = 32*z := by
  obtain ⟨b,rfl⟩ := ha
  obtain ⟨i,rfl⟩ := hn
  obtain ⟨c,hc⟩ := sub_one_dvd_pow_sub_one (((1:R)+8*b)^4) i
  rw [pow_mul, hc]
  exact ⟨(b+12*b^2+64*b^3+128*b^4)*c,by ring⟩

theorem critical_seven (hs : Odd s) (hx : x.Coprime 2) (hw : w ≤ 7) :
    K s 2 (x : ZMod (2^w)) 1 = 0 := by
  have hz : (128 : ZMod (2^w)) = 0 := by
    exact_mod_cast (cast_zero_iff _ _).mpr (pow_dvd_pow 2 hw)
  have he := odd_sq_cast (R := ZMod (2^w)) hx
  obtain ⟨u,hu⟩ := even_exponent_gain he (n := s-1) (by
    obtain ⟨i,hi⟩ := hs
    exact ⟨i,by omega⟩)
  obtain ⟨v,hv⟩ := even_exponent_gain he (n := s+1) (hs.add_odd odd_one)
  obtain ⟨z,hz'⟩ := he
  rw [K_two_fixed _ hs.pos,hu,hv,hz']
  linear_combination (z*((4+2^s)*(1+8*z)*u - (1+4*2^s)*v))*hz

theorem critical_eight (hs : s % 4 = 3) (hx : x.Coprime 2) (hw : w ≤ 8) :
    K s 2 (x : ZMod (2^w)) 1 = 0 := by
  have hz : (256 : ZMod (2^w)) = 0 := by
    exact_mod_cast (cast_zero_iff _ _).mpr (pow_dvd_pow 2 hw)
  have he := odd_sq_cast (R := ZMod (2^w)) hx
  obtain ⟨u,hu⟩ := even_exponent_gain he (n := s-1) ⟨(s-1)/2,by omega⟩
  obtain ⟨v,hv⟩ := fourth_exponent_gain he (n := s+1) (by omega)
  obtain ⟨z,hz'⟩ := he
  obtain ⟨a,ha⟩ := (show Even (4+(2:ZMod (2^w))^s) from
    (show Even (4:ZMod (2^w)) from ⟨2,by ring⟩).add (even_two_pow (by omega)))
  rw [K_two_fixed _ (by omega),hu,hv,hz',ha]
  linear_combination (z*(a*(1+8*z)*u - (1+4*2^s)*v))*hz

theorem critical_obstruction (hs : s % 4 = 1) :
    K s 2 (3 : ZMod 256) 1 = 128 := by
  have he : ∃ z : ZMod 256, (3:ZMod 256)^2 = 1+8*z := ⟨1,by ring⟩
  obtain ⟨u,hu⟩ := fourth_exponent_gain he (n := s-1) (by omega)
  have hv : ((3:ZMod 256)^2)^(s+1)-1 = 81*(32*u+1)-1 := by
    rw [show s+1 = 2+(s-1) by omega, pow_add]
    linear_combination 81*hu
  rw [K_two_fixed _ (by omega), hu,hv]
  have hz : (256 : ZMod 256) = 0 := by decide
  linear_combination ((4+2^s)*9*u - (1+4*2^s)*81*u - 10*2^s-3)*hz

theorem critical_three_obstruction : K 3 2 (3 : ZMod 512) 1 = 256 := by
  rw [K_two]
  decide

theorem zero_2_change {T : ZMod (2^w)} (hT : ∃ v, T = 1+4*v)
    (hz : T^2 = 1) : 2*(T-1) = 0 := by
  obtain ⟨v,hv⟩ := hT
  have hu := odd_unit (show Odd (2*v+1) from ⟨v,rfl⟩)
  apply hu.mul_left_inj.mp
  rw [zero_mul,hv]
  rw [hv] at hz
  linear_combination hz

end Detector
