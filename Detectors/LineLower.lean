import Detectors.OddValues
import Detectors.Minus

/-!
# Lower bounds for the class 2q modulo q²
-/
namespace Detector

variable {q X a b c Q s n : ℕ}

def baseValue (q : ℕ) := (q+1) / Nat.gcd (q+1) 12

def lineValue (q : ℕ) := baseValue q * (if q ≡ 1 [MOD 8] then 2 else 1)

theorem div_gcd_dvd_iff (ha : 0 < a) (b c : ℕ) :
    a / Nat.gcd a b ∣ c ↔ a ∣ b*c := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have h := (Nat.coprime_div_gcd_div_gcd hg).dvd_mul_left (n := c)
  rw [← h,← Nat.mul_dvd_mul_iff_left hg,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

theorem base_dvd (q c : ℕ) : baseValue q ∣ c ↔ q+1 ∣ 12*c :=
  div_gcd_dvd_iff (by omega) 12 c

theorem base_multiple (q : ℕ) : q+1 ∣ 12*baseValue q := (base_dvd _ _).mp (dvd_refl _)

theorem class_line (hq : q.Prime) (ho : Odd q) :
    Reduced (q^2) ((2*q:ℕ):ℤ) q q 1 2 := by
  have h3 : 3 ≤ q := by have h := hq.two_le;obtain ⟨i,hi⟩ := ho;omega
  simpa only [sq,pow_one] using line_reduced hq h3 1

theorem unit_odd_pow {R : Type*} [CommRing R] {x : R} (he : x^2 = 1) (hs : Odd s) :
    x^s = x := by
  obtain ⟨k,rfl⟩ := hs
  rw [pow_succ,pow_mul,he,one_pow,one_mul]

theorem mixed_scale (hq : q.Prime) (hs : Odd s) (he : (q:ZMod Q)^2 = 1)
    (hc : q.Coprime n) : num s (q*n) ≡ (q+1)*num s n [MOD Q] := by
  have hs' := hs.add_even (show Even (2:ℕ) from even_two)
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [cast_num,moment_mul _ _ hc,moment_prime _ _ hq,Nat.cast_mul,
    Nat.cast_add,Nat.cast_pow,Nat.cast_one,unit_odd_pow he hs,unit_odd_pow he hs',he,pow_zero]
  ring

theorem large_square (ho : Odd q) : (q : ZMod (2*(q+1)))^2 = 1 := by
  rw [← Nat.cast_pow,← Nat.cast_one (R := ZMod (2*(q+1))),
    ZMod.natCast_eq_natCast_iff,Nat.ModEq.comm]
  obtain ⟨k,rfl⟩ := ho
  rw [Nat.modEq_iff_dvd' (Nat.one_le_pow 2 _ (by omega))]
  exact ⟨k,by apply Nat.sub_eq_of_eq_add; ring⟩

theorem num_even (hs : Odd s) (n : ℕ) : 2 ∣ num s n :=
  (show 2 ∣ den s by unfold den; split <;> decide).trans (den_dvd_num hs _)

theorem line_lower (hq : q.Prime) (ho : Odd q) (X : ℕ) :
    baseValue q ∣ joint (q^2) ((2*q:ℕ):ℤ) X := by
  have H := class_line hq ho
  rw [dvd_joint_iff H.pos]
  intro s hs
  apply (dvd_g_iff H.pos hs).mpr
  intro m hm
  obtain ⟨_,n,_,rfl,he,_⟩ := H.index.mp hm
  have hn : n.Coprime q := he.gcd_eq.trans H.cop
  have h := mixed_scale hq hs (large_square ho) hn.symm
  have hd : 2*(q+1) ∣ num s (q*n) := (h.dvd_iff (dvd_refl _)).mpr
    (by rw [mul_comm 2];exact mul_dvd_mul (dvd_refl _) (num_even hs _))
  rw [base_dvd,← Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),← mul_assoc]
  rw [← den_mul_b hs] at hd
  exact hd.trans (mul_dvd_mul (den_dvd_24 s) (dvd_refl _))

theorem line_extra (hq : q.Prime) (ho : Odd q) (he : q ≡ 1 [MOD 8]) (X : ℕ) :
    2 ∣ joint (q^2) ((2*q:ℕ):ℤ) X := by
  have H := class_line hq ho
  have hq16 : (q:ZMod 16)^2 = 1 := by
    have h8 : (q:ZMod 8) = 1 := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr he).trans Nat.cast_one
    obtain ⟨i,hi⟩ := mod8_decomp (t := q) 1 (by simpa using h8) (by decide)
    rw [hi]
    push_cast
    have hz : (16:ZMod 16) = 0 := by decide
    linear_combination ((i:ZMod 16)+4*i^2)*hz
  have h2 : 2 ∣ q+1 := even_iff_two_dvd.mp (ho.add_odd odd_one)
  rw [dvd_joint_iff H.pos]
  intro s hs
  apply (dvd_g_iff H.pos hs).mpr
  intro m hm
  obtain ⟨_,n,_,rfl,he',_⟩ := H.index.mp hm
  have hn : n.Coprime q := he'.gcd_eq.trans H.cop
  have h := mixed_scale hq hs hq16 hn.symm
  have hc : 2^(cost 2 s+1) ∣ 16 := by
    by_cases h1 : s = 1
    · rw [h1,cost_two_first];decide
    · rw [cost_two h1];decide
  have hd := (b_pp Nat.prime_two hs n 0).mp (one_dvd _)
  apply (b_pp Nat.prime_two hs _ 1).mpr
  rw [h.dvd_iff hc,pow_succ']
  exact mul_dvd_mul h2 hd

theorem line_lower_full (hq : q.Prime) (ho : Odd q) (X : ℕ) :
    lineValue q ∣ joint (q^2) ((2*q:ℕ):ℤ) X := by
  have hd := line_lower hq ho X
  unfold lineValue
  split
  · rename_i he
    have hu : (baseValue q).Coprime 2 := by
      apply Nat.coprime_comm.mpr
      rw [Nat.prime_two.coprime_iff_not_dvd]
      intro h
      have h2 : 2 ∣ Nat.gcd (q+1) 12 :=
        Nat.dvd_gcd (even_iff_two_dvd.mp (ho.add_odd odd_one)) (by decide)
      have h4 := mul_dvd_mul h2 h
      rw [baseValue,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at h4
      have hb := (he.of_dvd (by decide : 4 ∣ 8)).add_right 1
      exact (by decide : ¬4 ∣ 1+1) ((hb.dvd_iff (dvd_refl _)).mp h4)
    exact hu.mul_dvd_of_dvd_of_dvd hd (line_extra hq ho he X)
  · rwa [mul_one]

end Detector
