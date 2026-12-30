import Detectors.LineOdd

/-!
# Theorem 7, the exact formula at q²
-/
namespace Detector
variable {q e X : ℕ}

theorem line_two_upper (hq : q.Prime) (ho : Odd q) (h1 : ¬q ≡ 1 [MOD 8]) (he : 0 < e)
    (hd : 2^e ∣ joint (q^2) ((2*q:ℕ):ℤ) X) : 2^(2+e) ∣ q+1 := by
  have h := mul_dvd_mul (dvd_refl 8) (line_witness hq ho (show Odd 3 by decide) hd)
  have hodd := ho.pow (n := 3)
  have hc : Nat.Coprime 2 (q^3+8) := Nat.coprime_two_left.mpr (hodd.add_even (by decide))
  rw [twoq_next hq ho,show 8*2^e = 2^(3+e) by rw [pow_add]; rfl,(hc.pow_left _).dvd_mul_right] at h
  have h16 := (pow_dvd_pow 2 (show 4 ≤ 3+e by omega)).trans h
  have hq16 : (q:ZMod 16)^2 = 1 := by
    have hz := (cast_zero_iff 16 _).mpr h16
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hq.pos),Nat.cast_one,Nat.cast_pow] at hz
    exact sub_eq_zero.mp hz
  have hq7 : (q:ZMod 8) = 7 := by
    have hr := (show ∀ T : ZMod 16, T^2 = 1 →
        ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8) T = 1 ∨
        ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8) T = 7 by decide) _ hq16
    rw [map_natCast] at hr
    exact hr.resolve_left (fun h => h1 ((ZMod.natCast_eq_natCast_iff _ _ _).mp
      (h.trans Nat.cast_one.symm)))
  obtain ⟨k,hk⟩ := mod8_decomp (t := q) 7 (by simpa using hq7) (by decide)
  have hck : Nat.Coprime 2 (3+4*k) := Nat.coprime_two_left.mpr ⟨1+2*k,by omega⟩
  have hf : q^2-1 = 2*((3+4*k)*(q+1)) := by
    rw [hk];apply Nat.sub_eq_of_eq_add;ring
  rw [hf,show 3+e = 1+(2+e) by omega,pow_add,pow_one,
    Nat.mul_dvd_mul_iff_left (by decide), (hck.pow_left _).dvd_mul_left] at h
  exact h

theorem line_two_extra (hq : q.Prime) (ho : Odd q) (h1 : q ≡ 1 [MOD 8]) :
    ¬ 2^2 ∣ joint (q^2) ((2*q:ℕ):ℤ) X := by
  intro hd
  have H := class_line hq ho
  have h := hd.trans (joint_dvd_g H.pos odd_one)
  have hq2 := Nat.coprime_two_right.mpr ho
  have h2q := Nat.prime_two.coprime_iff_not_dvd.mp hq2.symm
  rw [g_local H Nat.prime_two part_one odd_one,cost_two_first] at h
  have j := h 3 ⟨by decide,fun h => (h2q h).elim⟩
  have h3 : 3 ≤ q := by have h := hq.two_le;obtain ⟨i,hi⟩ := ho;omega
  obtain ⟨z,hz,hz',ht⟩ := half_probe h3 (h1.of_dvd (by decide))
  have hF := j.2 z (hz.mul_right (hz'.pow_right _)) ht
  change F 1 (q*8) (z:ZMod 8) = 0 at hF
  have hq8 : (q:ZMod 8) = 1 := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr h1).trans Nat.cast_one
  rw [F,W_first,sigma_mul _ (hq2.pow_right 3),sigma_mul _ (hq2.pow_right 3)] at hF
  rw [show sigma 1 (2^3) = 15 by decide,show sigma 3 (2^3) = 585 by decide,
    ← moment_zero,← moment_zero,moment_prime _ _ hq,moment_prime _ _ hq] at hF
  push_cast at hF
  rw [hq8] at hF
  have hz8 := pow_unit hz' 3
  rw [show (2^3:ℕ).totient = 4 by decide] at hz8
  exact (show ∀ z : ZMod 8, z^4 = 1 →
      (1^1+1^0)*15*z*(1-1*2^3*z^2+(1*2^3)^2*z^2*z^2) -
        (1^3+1^0)*585*z^3 ≠ 0 by decide) _ hz8 hF

theorem line_upper (hq : q.Prime) (ho : Odd q) (X : ℕ) :
    joint (q^2) ((2*q:ℕ):ℤ) X ∣ lineValue q := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  have he' := Nat.pos_of_ne_zero he
  have hneq : p ≠ q := by
    intro heq;subst p
    exact line_not_q hq ho ((dvd_pow (dvd_refl q) he).trans hd)
  have hN := base_multiple q
  unfold lineValue
  by_cases h2 : p = 2
  · subst p
    split
    · rename_i h1
      have hle : e ≤ 1 := by
        by_contra hn
        exact line_two_extra hq ho h1 ((pow_dvd_pow 2 (show 2 ≤ e by omega)).trans hd)
      exact dvd_mul_of_dvd_right ((pow_dvd_pow 2 hle).trans (by rw [pow_one])) _
    · rename_i h1
      have h := (line_two_upper hq ho h1 he' hd).trans hN
      rw [pow_add,show 12 = 2^2*3 by decide,mul_assoc,
        Nat.mul_dvd_mul_iff_left (by decide),
        ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_mul_left] at h
      rwa [mul_one]
  apply dvd_mul_of_dvd_left
  by_cases h3 : p = 3
  · subst p
    have h := (line_three hq ho hneq.symm he' hd).trans hN
    rw [pow_succ',show 12 = 3*4 by decide,mul_assoc,
      Nat.mul_dvd_mul_iff_left (by decide),((show Nat.Coprime 3 4 by decide).pow_left _).dvd_mul_left] at h
    exact h
  have h5 : 5 ≤ p := by
    have h := hp.two_le
    have h4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
    omega
  have ha := hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr hneq)
  have hs := (joint_external_all (class_line hq ho) hp h5 ha).mp hd 1 odd_one
  rw [← moment_zero,moment_prime _ _ hq,pow_one,pow_zero] at hs
  have hcp : p.Coprime 12 := by
    rw [show 12 = 2^2*3 by decide]
    exact ((Nat.coprime_primes hp Nat.prime_two).mpr h2 |>.pow_right 2).mul_right
      ((Nat.coprime_primes hp Nat.prime_three).mpr h3)
  exact (hcp.pow_left _).dvd_of_dvd_mul_left (hs.trans hN)

/-- The extra dyadic factor is essential, for instance at q = 17. -/
theorem line_formula (hq : q.Prime) (ho : Odd q) (X : ℕ) :
    joint (q^2) ((2*q:ℕ):ℤ) X =
      (q+1) / Nat.gcd (q+1) 12 * 2^(if q ≡ 1 [MOD 8] then 1 else 0) := by
  have he := Nat.dvd_antisymm (line_upper hq ho X) (line_lower_full hq ho X)
  rw [he,lineValue,baseValue]
  split <;> simp

end Detector
