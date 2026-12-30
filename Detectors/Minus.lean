import Detectors.Dyadic

/-!
# The negative product class at two

Two probes exclude precision 32 for every odd s ≥ 3.
-/
namespace Detector

variable {R : Type*} [CommRing R] {g s t : ℕ}

theorem mod8_decomp (a : ℕ) (ht : (t:ZMod 8) = (a:ZMod 8)) (ha : a < 8) :
    ∃ z : ℕ, t = a+8*z := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp ht
  have h' : t % 8 = a := Eq.trans h (Nat.mod_eq_of_lt ha)
  exact ⟨t/8,by rw [← h']; exact (Nat.mod_add_div _ _).symm⟩

theorem mod8_plus (ht : (t:ZMod 8) = 1) : ∃ z : R, (t:R) = 1+4*z := by
  obtain ⟨z,hz⟩ := mod8_decomp 1 (by simpa using ht) (by decide)
  refine ⟨2*z,?_⟩
  rw [hz]
  push_cast
  ring

theorem mod8_minus (ht : (t:ZMod 8) = 7) : ∃ z : R, (t:R) = -1+4*z := by
  obtain ⟨z,hz⟩ := mod8_decomp 7 (by simpa using ht) (by decide)
  refine ⟨2+2*z,?_⟩
  rw [hz]
  push_cast
  ring

private def expr3 (n x T : ZMod 32) := (9+n^2*9*T^2)*(x^8+x^2*T^3) -
  n^2*(2*n-1)*(x^6*T^2+x^4*T^3) - (x^10+T^5)

private theorem probe3 : ∀ n t : ZMod 32, (n = 2 ∨ n = 4 ∨ n^2 = 0) →
    ZMod.castHom (by decide : 8 ∣ 32) (ZMod 8) t = 7 →
    expr3 n 1 t = 0 → expr3 n 3 t = 0 → False := by decide

theorem minus_three (hg : 0 < g) (ht : (t:ZMod 8) = 7) :
    ¬ Row 3 (2^g) 2 5 t := by
  intro H
  have h (x : ℕ) (hx : x.Coprime 2) : expr3 (2^g) x t = 0 := by
    have e := H x hx
    change K 3 (2^g) (x : ZMod 32) t = 0 at e
    rw [K,moment_zero,moment_shift,moment_s2 (by decide),moment_zero,
      Nat.cast_mul,Nat.cast_mul,two_sigma_one,two_sigma_three hg (by decide),
      sigma_small Nat.prime_two 5 g (by decide : 32 ∣ 2^5),one_mul] at e
    push_cast at e
    exact e
  have hn : (2:ZMod 32)^g = 2 ∨ (2:ZMod 32)^g = 4 ∨ ((2:ZMod 32)^g)^2 = 0 := by
    rcases Nat.eq_or_lt_of_le hg with h1 | h1
    · rw [← h1]; decide
    rcases Nat.eq_or_lt_of_le h1 with h2 | h2
    · rw [← h2]; decide
    right; right
    rw [← pow_mul]
    exact pow_zero_mod (w := 5) (p := 2) (by omega)
  exact probe3 _ (t:ZMod 32) hn (by rw [map_natCast,ht]) (h 1 (by decide)) (h 3 (by decide))

theorem minus_high (hg : 0 < g) (hs : 5 ≤ s) (ho : Odd s)
    (hu : t.Coprime 2) (ht : (t:ZMod 8) = 7) :
    ¬ Row s (2^g) 2 5 t := by
  intro H
  have h := H 1 (by decide)
  rw [K_high Nat.prime_two hg (by omega) hs, Nat.cast_ofNat,Nat.cast_one] at h
  have hD := even_two_pow (R := ZMod 32) hg
  have h1 := odd_unit (w := 5) (odd_one.sub_even (hD.pow_of_ne_zero (by decide : 2 ≠ 0)))
  have h2 := (odd_unit (w := 5) (Nat.coprime_two_right.mp hu).natCast).pow s
  have hT : (t:ZMod 32)^2 = 1 := by
    apply sub_eq_zero.mp
    apply (h1.mul h2).mul_right_inj.mp
    rw [mul_zero]
    linear_combination -h
  have ht' : (t:ZMod 32)^s = t := by
    obtain ⟨j,hj⟩ := ho
    rw [hj,pow_add,pow_mul,hT,one_pow,one_mul,pow_one]
  have hh := H 3 (by decide)
  rw [K_high Nat.prime_two hg (by omega) hs, Nat.cast_ofNat, Nat.cast_ofNat,
    pow_add _ (2*s) 2,pow_add _ (2*s) 4,pow_add _ s 2,hT,ht'] at hh
  have h3 : ∃ z : ZMod 32, (3 : ZMod 32)^(2*s) = 1+8*z := by
    obtain ⟨z,hz⟩ := odd_sq_cast (R := ZMod 32)
      (Nat.coprime_two_right.mpr ((show Odd 3 by decide).pow (n := s)))
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm s] at hz
    exact ⟨z,hz⟩
  obtain ⟨z,hz⟩ := h3
  obtain ⟨v,hv⟩ := hD
  obtain ⟨a,ha⟩ := mod8_minus (R := ZMod 32) ht
  rw [hz,hv,ha] at hh
  have h0 : (32:ZMod 32) = 0 := by decide
  have h16 : (16:ZMod 32) = 0 := by
    linear_combination hh - (a - 18*z - 3 + v^2*(10 + 8*z - 36*a))*h0
  exact (by decide : (16:ZMod 32) ≠ 0) h16

theorem minus_bound (hg : 0 < g) (hs : 3 ≤ s) (ho : Odd s)
    (hu : t.Coprime 2) (ht : (t:ZMod 8) = 7) : ¬ Row s (2^g) 2 5 t := by
  by_cases h : s = 3
  · rw [h]; exact minus_three hg ht
  have h5 : 5 ≤ s := by obtain ⟨i,hi⟩ := ho; omega
  exact minus_high hg h5 ho hu ht

end Detector
