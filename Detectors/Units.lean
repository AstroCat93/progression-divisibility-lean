import Detectors.PrimeForm

/-!
# Inputs coprime to the step

At h=1 the pair and central term factor. The dyadic unit calculation
takes place in the actual residue ring, including arbitrary lifts.
-/
namespace Detector

variable {R : Type*} [CommRing R] {s u w p a o C h : ℕ}

theorem odd_quotient {x y : R} (hx : Odd x) (hy : Odd y) (hs : Odd s) :
    ∃ z, Odd z ∧ x^s + y^s = (x+y)*z := by
  obtain ⟨n,rfl⟩ := hs
  induction n with
  | zero => exact ⟨1,odd_one,by simp⟩
  | succ n ih =>
    obtain ⟨z,hz,he⟩ := ih
    refine ⟨x^(2*n+2) + y^(2*n+2) - x*y*z,
      (hx.pow.add_odd hy.pow).sub_odd ((hx.mul hy).mul hz), ?_⟩
    linear_combination -x*y*he

theorem odd_unit {z : ZMod (2^w)} (hz : Odd z) : IsUnit z := by
  obtain ⟨a,rfl⟩ := hz
  rw [add_comm]
  apply IsNilpotent.isUnit_one_add
  refine ⟨w,?_⟩
  rw [mul_pow,show (2 : ZMod (2^w))^w = 0 by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^w),zero_mul]

theorem P_unit_transfer (hs : Odd s) (x y : R) (h : P 1 1 x y = 0) : P s 1 x y = 0 := by
  obtain ⟨z,he⟩ := hs.add_dvd_pow_add_pow x y
  rw [P_one,he]
  rw [P_one,pow_one,pow_one] at h
  linear_combination z*h

theorem F_unit_transfer (hs : Odd s) (z : R) (h : F 1 1 z = 0) : F s 1 z = 0 := by
  rw [F, W_one, pow_one] at h
  rw [F, W_one, show s = (s-1) + 1 by have := hs.pos; omega,pow_succ]
  linear_combination z^(s-1)*h

theorem P_unit_two (hs : Odd s) {x y : ZMod (2^w)} (hx : Odd x) (hy : Odd y) :
    P s 1 x y = 0 ↔ P 1 1 x y = 0 := by
  refine ⟨fun h => ?_,P_unit_transfer hs x y⟩
  obtain ⟨z,hz,he⟩ := odd_quotient hx hy hs
  apply (odd_unit hz).mul_right_inj.mp
  rw [P_one,he] at h
  rw [P_one,pow_one,pow_one,mul_zero]
  linear_combination h

theorem F_unit_two (hs : Odd s) {z : ZMod (2^w)} (hz : Odd z) :
    F s 1 z = 0 ↔ F 1 1 z = 0 := by
  refine ⟨fun h => ?_,F_unit_transfer hs z⟩
  rw [F,W_one] at h
  rw [F,W_one,pow_one]
  have he : (z^2-1)*(z^2-1) = 0 := by
    apply ((odd_unit hz).pow s).mul_right_inj.mp
    rw [← mul_assoc,mul_zero,h]
  rw [mul_assoc,he,mul_zero]

theorem Tests.down (H : Tests s h a o C (p^w)) (hu : u ≤ w) :
    Tests s h a o C (p^u) := by
  by_cases h0 : u = 0
  · rw [h0,pow_zero]
    exact ⟨fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩
  have aux (x : ℕ) (hx : x.Coprime (a*p^u)) : x.Coprime (a*p^w) := by
    obtain ⟨h1,h2⟩ := Nat.coprime_mul_iff_right.mp hx
    exact h1.mul_right ((Nat.Coprime.of_dvd_right (dvd_pow (dvd_refl p) h0) h2).pow_right w)
  exact ⟨fun _ _ hx hy he => P_map (pow_dvd_pow _ hu) (H.1 _ _ (aux _ hx) (aux _ hy) he),
    fun _ hz he => F_map (pow_dvd_pow _ hu) (H.2 _ (aux _ hz) he)⟩

theorem Tests.of_first {Q : ℕ} (H : Tests 1 1 a o C Q) (hs : Odd s) :
    Tests s 1 a o C Q :=
  ⟨fun _ _ hx hy he => P_unit_transfer hs _ _ (H.1 _ _ hx hy he),
    fun _ hz he => F_unit_transfer hs _ (H.2 _ hz he)⟩

theorem Tests.two_first (H : Tests s 1 a o C (2^w)) (hs : Odd s) :
    Tests 1 1 a o C (2^w) := by
  by_cases h0 : w = 0
  · rw [h0,pow_zero]
    exact ⟨fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩
  have aux (x : ℕ) (hx : x.Coprime (a*2^w)) : Odd (x : ZMod (2^w)) := by
    exact (Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right
      (dvd_mul_of_dvd_right (dvd_pow (dvd_refl 2) h0) _) hx)).natCast
  exact ⟨fun _ _ hx hy he => (P_unit_two hs (aux _ hx) (aux _ hy)).mp (H.1 _ _ hx hy he),
    fun _ hz he => (F_unit_two hs (aux _ hz)).mp (H.2 _ hz he)⟩

end Detector
