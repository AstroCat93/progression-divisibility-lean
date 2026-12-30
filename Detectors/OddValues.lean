import Detectors.Scaled

/-!
# Theorem 4. Exact realization of every positive odd simultaneous gcd
-/
namespace Detector

variable {q N X v : ℕ}

theorem half_probe (h3 : 3 ≤ q) (he : q ≡ 1 [MOD 4]) :
    ∃ z, z.Coprime q ∧ z.Coprime 2 ∧ 2^3*(z*z) ≡ 2 [MOD q] := by
  have hd := (Nat.modEq_iff_dvd' (show 1 ≤ q by omega)).mp he.symm
  obtain ⟨k,hk⟩ := hd
  let z := 2*k+1
  have hz : 2*z = q+1 := by unfold z; omega
  have hm : 2*z ≡ 1 [MOD q] := by rw [hz]; simp [Nat.ModEq,Nat.add_mod]
  have ht : (2*z).Coprime q := hm.gcd_eq.trans (Nat.coprime_one_left _)
  refine ⟨z,(Nat.coprime_mul_iff_left.mp ht).2,Nat.coprime_two_right.mpr ⟨k,rfl⟩,?_⟩
  rw [show 2^3*(z*z) = 2*((2*z)*(2*z)) by ring]
  simpa only [one_mul,mul_one] using (hm.mul hm).mul_left 2

theorem part_one {p : ℕ} : Part p 1 0 1 := ⟨by simp,Nat.coprime_one_left _⟩

theorem plain_two (hq : q.Prime) (h3 : 3 ≤ q) (he : q ≡ 1 [MOD 4]) :
    ¬2 ∣ g 1 q 2 X := by
  intro H
  have hq2 := small_unit hq (by decide : 0 < 2) (by omega)
  rw [← pow_one 2,g_local (plain_reduced hq h3) Nat.prime_two part_one odd_one,
    cost_two_first] at H
  have h := H 3 ⟨by decide, fun hd =>
    (Nat.prime_two.coprime_iff_not_dvd.mp hq2 hd).elim⟩
  rw [one_mul] at h
  obtain ⟨z,hz,hz',hm⟩ := half_probe h3 he
  exact first_no_diag (by decide : 2 ≤ 3) hz' (h.2 z (hz.mul_right (hz'.pow_right _)) hm)

theorem plain_three (hq : q.Prime) (h4 : 4 ≤ q) :
    ¬3 ∣ g 1 q 2 X := by
  intro H
  have hq3 := small_unit hq (by decide : 0 < 3) (by omega)
  have hd := Nat.prime_three.coprime_iff_not_dvd.mp hq3
  have hr := plain_reduced hq (by omega)
  rw [← pow_one 3,g_local hr Nat.prime_three part_one odd_one,cost_three] at H
  have h := H 2 ⟨by decide, fun hd' => (hd hd').elim⟩
  rw [one_mul] at h
  have hv : Row 1 (3^2) 3 2 1 :=
    fun _ hx => h.K_free Nat.prime_three hq.pos hd (hq3.pow_left _) hr.cop
      (Nat.coprime_one_left _) hx
  have ht := (first_three_at_nine (by decide : 0 < 2) (Nat.coprime_one_left _) ).mp hv
  exact (by decide : ¬((2 = 1 ∧ (↑(1:ℕ):ZMod 9) = 1) ∨
    (2 ≤ 2 ∧ (↑(1:ℕ):ZMod 9) = 4))) ht

private theorem K_eq_three {R : Type*} [CommRing R] : K 1 1 (3:R) 2 = -440 := by
  simp only [K,moment_one,Nat.cast_one]
  ring

theorem line_prime (hq : q.Prime) (hl : 11 < q) (v : ℕ) :
    ¬q ∣ g 1 (q*q^v) ((2*q^v:ℕ):ℤ) X := by
  intro H
  have hr := line_reduced hq (by omega) v
  conv_lhs at H => rw [← pow_one q]
  rw [single_local hr hq (dvd_refl _) odd_one,
    cost_large hq (by omega),zero_add] at H
  have h := H.row hq hq.pos hr.cop hr.cop (by rw [one_mul])
  by_cases hv : v = 0
  · rw [hv,pow_zero] at h
    have he := h 3 (small_unit hq (by decide) (by omega))
    rw [pow_one,Nat.cast_ofNat,Nat.cast_ofNat] at he
    have hz : (↑(440:ℕ):ZMod q) = 0 := by
      rw [K_eq_three] at he
      rw [Nat.cast_ofNat]
      exact neg_eq_zero.mp he
    have hd := (cast_zero_iff _ _).mp hz
    rw [show 440 = (2^3*5)*11 by decide,hq.dvd_mul,hq.dvd_mul] at hd
    rcases hd with (hd | hd) | hd
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow hd);omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) hd;omega
    · have := Nat.le_of_dvd (by decide : 0 < 11) hd;omega
  · have ht := (first_large hq (by omega) (by omega) hr.cop h).1
    omega

theorem big_base (hq : q.Prime) (hN : 0 < N) (hc : q ≡ 1 [MOD 72*N]) : 73 ≤ q := by
  have h := (Nat.modEq_iff_dvd' hq.one_lt.le).mp hc.symm
  have h' := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) h
  omega

/-- Theorem 4. Formula for every allowed choice of q and every tail. -/
theorem realize_odd (hN : Odd N) (hq : q.Prime) (hc : q ≡ 1 [MOD 72*N]) (X : ℕ) :
    joint (q*q^(N-1)) ((2*q^(N-1):ℕ):ℤ) X = N := by
  have hbig := big_base hq hN.pos hc
  have H := line_reduced hq (by omega) (N-1)
  obtain ⟨k,hk⟩ := scaled_lower hq (by omega) hN.pos hc X
  suffices k = 1 by rw [hk,this,mul_one]
  by_contra he
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd he
  have hd : N*p ∣ joint (q*q^(N-1)) ((2*q^(N-1):ℕ):ℤ) X := by
    rw [hk]; exact mul_dvd_mul (dvd_refl _) hpk
  by_cases h2 : p = 2
  · subst p
    exact plain_two hq (by omega) (hc.of_dvd (dvd_mul_of_dvd_left (by decide) _))
      (scaled_small hq (by omega) hN.pos hc (by decide) hd)
  by_cases h3 : p = 3
  · subst p
    exact plain_three hq (by omega) (scaled_small hq (by omega) hN.pos hc (by decide) hd)
  have h5 : 5 ≤ p := by
    have h := hp.two_le
    have h4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
    omega
  by_cases heq : p = q
  · subst p
    exact line_prime hq (by omega) (N-1) ((dvd_mul_left q N).trans
      (hd.trans (joint_dvd_g H.pos odd_one)))
  let e := padicValNat p N
  have hpq : ¬p ∣ q := hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr heq)
  have hd' : p^(e+1) ∣ joint (q*q^(N-1)) ((2*q^(N-1):ℕ):ℤ) X := by
    rw [pow_succ]
    exact (mul_dvd_mul pow_padicValNat_dvd (dvd_refl p)).trans hd
  have h := (joint_external_all H hp h5 hpq).mp hd'
  have hz := odd_sigma_upper hq hN.pos (h 1 odd_one) (h N hN)
  exact ((order_eq hp hN.pos).mp (rfl : padicValNat p N = e)).2 hz

theorem every_odd (hN : Odd N) :
    ∃ A : ℕ, 0 < A ∧ ∃ B : ℤ, ∀ X, joint A B X = N := by
  have h := hN.pos
  letI : NeZero (72*N) := ⟨by positivity⟩
  obtain ⟨q,_,hq,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (isUnit_one (M := ZMod (72*N))) 1
  have hc : q ≡ 1 [MOD 72*N] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (he.trans Nat.cast_one.symm)
  exact ⟨_,mul_pos hq.pos (pow_pos hq.pos _),_,realize_odd hN hq hc⟩

end Detector
