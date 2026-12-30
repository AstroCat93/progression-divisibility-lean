import Detectors.LineLower

/-!
# Odd prime upper bounds for the q² class

At three a pair at input order one is enough. The products 1 and 2
replace the need to write down the auxiliary primes explicitly.
-/
namespace Detector
variable {r q e X p : ℕ}

theorem num_distinct (hr : r.Prime) (hq : q.Prime) (hne : r ≠ q) (s : ℕ) :
    num s (r*q) = (r^s+q^s)*(r^2-1)*(q^2-1) := by
  have h := num_two (R := ℤ) s hr hq (Nat.coprime_one_left _) (Nat.coprime_one_left _) hne
  rw [one_mul,W_one,W_one,P_one] at h
  apply (Nat.cast_injective (R := ℤ))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub (Nat.one_le_pow 2 _ hr.pos),
    Nat.cast_sub (Nat.one_le_pow 2 _ hq.pos),Nat.cast_one,Nat.cast_pow]
  rw [h]
  ring

theorem twoq_first (hq : q.Prime) (ho : Odd q) :
    2*b 1 (2*q) = (q^2-1)*(q+2) := by
  have h : 2 ≠ q := by intro h;subst q;exact (by decide : ¬Odd 2) ho
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  rw [← mul_assoc,show 3*2 = den 1 by rfl,den_mul_b odd_one,num_distinct Nat.prime_two hq h 1,
    show 2^2-1 = 3 by decide]
  ring

theorem twoq_next (hq : q.Prime) (ho : Odd q) :
    8*b 3 (2*q) = (q^2-1)*(q^3+8) := by
  have h : 2 ≠ q := by intro h;subst q;exact (by decide : ¬Odd 2) ho
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  rw [← mul_assoc,show 3*8 = den 3 by rfl,den_mul_b (by decide),
    num_distinct Nat.prime_two hq h 3,show 2^2-1 = 3 by decide]
  ring

theorem line_witness {s m : ℕ} (hq : q.Prime) (ho : Odd q) (hs : Odd s)
    (hd : m ∣ joint (q^2) ((2*q:ℕ):ℤ) X) : m ∣ b s (2*q) := by
  have ha := (class_line hq ho).pos
  rw [joint_tail ha _ X 0] at hd
  exact (dvd_g_iff ha hs).mp (hd.trans (joint_dvd_g ha hs)) _
    ⟨mul_pos (by decide) hq.pos, Nat.zero_le _, Int.ModEq.refl _⟩

theorem line_not_q (hq : q.Prime) (ho : Odd q) : ¬ q ∣ joint (q^2) ((2*q:ℕ):ℤ) X := by
  intro hd
  have h := dvd_mul_of_dvd_right (line_witness hq ho odd_one hd) 2
  rw [twoq_first hq ho,hq.dvd_mul] at h
  rcases h with h | h
  · have h' := (cast_zero_iff _ _).mpr h
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hq.pos),Nat.cast_pow,Nat.cast_one,
      ZMod.natCast_self,zero_pow (by decide : 2 ≠ 0),zero_sub,neg_eq_zero] at h'
    letI : Fact q.Prime := ⟨hq⟩
    exact one_ne_zero h'
  · have h2 := (Nat.dvd_add_right (dvd_refl q)).mp h
    exact hq.coprime_iff_not_dvd.mp (Nat.coprime_two_right.mpr ho) h2

theorem line_three (hq : q.Prime) (ho : Odd q) (hq3 : q ≠ 3) (he : 0 < e)
    (hd : 3^e ∣ joint (q^2) ((2*q:ℕ):ℤ) X) : 3^(e+1) ∣ q+1 := by
  have H := class_line hq ho
  have h3q := (Nat.coprime_primes hq Nat.prime_three).mpr hq3
  have ha := Nat.prime_three.coprime_iff_not_dvd.mp h3q.symm
  have h := hd.trans (joint_dvd_g H.pos odd_one)
  rw [g_local H Nat.prime_three part_one odd_one,cost_three,add_comm 1 e] at h
  have j := h 1 ⟨by decide,fun h => (ha h).elim⟩
  rw [pow_one] at j
  have row (t : ℕ) (ht : t.Coprime 3) := j.K_free Nat.prime_three hq.pos ha h3q.symm
    H.cop ht (Nat.coprime_one_left _)
  have h2 := K_map (pow_dvd_pow 3 (show 2 ≤ e+1 by omega)) (row 2 (by decide))
  have ht : (q:ZMod 3) = 2 := by
    change K 1 (q*3) (↑(1:ℕ):ZMod 9) (↑(2:ℕ):ZMod 9) = 0 at h2
    rw [K_first,sigma_mul _ h3q,sigma_mul _ h3q,
      show sigma 1 3 = 4 by decide,show sigma 3 3 = 28 by decide,
      ← moment_zero,← moment_zero,moment_prime _ _ hq,moment_prime _ _ hq] at h2
    push_cast at h2
    have ht' : ∀ t : ZMod 9,
        (t+1)*4*((1+(t*3)^2*2^2)*(1^4+1^2*2)-t*3*(1^2*2^2+1^4*2))-
          (t^3+1)*28*(1^6+2^3)=0 →
          ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) t = 2 := by decide
    have hz := ht' q (by convert h2 using 1; ring)
    rwa [map_natCast] at hz
  have h1 := row 1 (by decide)
  rw [Nat.cast_one,show K 1 (q*3) (1:ZMod (3^(e+1))) 1 =
      2*num 1 (q*3) by
        simpa only [one_mul,one_pow,P_self,F,W_at_one] using
          (K_eq 1 (q*3) (1:ZMod (3^(e+1))) 1)] at h1
  have hh : 3^(e+1) ∣ 2*num 1 (q*3) := (cast_zero_iff _ _).mp
    (by rw [Nat.cast_mul,Nat.cast_ofNat];exact h1)
  have hm : Nat.Coprime 3 (q+3) := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    rw [← cast_zero_iff,Nat.cast_add,ht,ZMod.natCast_self];decide)
  have hn : Nat.Coprime 3 (q-1) := Nat.prime_three.coprime_iff_not_dvd.mpr (by
    rw [← cast_zero_iff,Nat.cast_sub hq.pos,Nat.cast_one,ht];decide)
  have heq : q^2-1 = (q-1)*(q+1) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    rw [hk,Nat.succ_sub_one,Nat.succ_eq_add_one];apply Nat.sub_eq_of_eq_add;ring
  rw [num_distinct hq Nat.prime_three hq3,pow_one,pow_one,heq,
    show 3^2-1 = 8 by decide] at hh
  rw [((show Nat.Coprime 3 2 by decide).pow_left _).dvd_mul_left,
    ((show Nat.Coprime 3 8 by decide).pow_left _).dvd_mul_right,
    (hm.pow_left _).dvd_mul_left,(hn.pow_left _).dvd_mul_left] at hh
  exact hh

end Detector
