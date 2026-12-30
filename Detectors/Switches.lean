import Detectors.PanelBounds

/-!
# Switching a simultaneous order between zero and one
-/
namespace Detector
open Finset
variable {p q k j v n h e s A a C X r : ℕ} {B : ℤ} {S : Finset ℕ} {Q : ℕ → ℕ}

theorem Eligible.cancel (E : Eligible k p) (hj : Odd j) (hd : halfOrder p ∣ j)
    {x y : ℕ} (he : ((x*y:ℕ):ZMod p) = -1) (hx : x.Coprime p) :
    (x:ZMod p)^j + (y:ZMod p)^j = 0 := by
  obtain ⟨i,hi⟩ := hd
  have h1 : ((x:ZMod p)^j)^2 = 1 := by
    rw [hi,pow_mul,← pow_mul,mul_comm i,pow_mul,E.order hx,one_pow]
  have h2 : (x:ZMod p)^j * (y:ZMod p)^j = -1 := by
    rw [← mul_pow,← Nat.cast_mul,he,hj.neg_pow,one_pow]
  apply (((ZMod.isUnit_iff_coprime _ _).mpr hx).pow j).mul_right_inj.mp
  rw [mul_add,← sq,h1,h2,add_neg_cancel,mul_zero]

theorem Eligible.sigma_cancel (E : Eligible k p) (hj : Odd j) (hd : halfOrder p ∣ j)
    (hv : (v:ZMod p) = -1) (hc : v.Coprime p) : (sigma j v:ZMod p) = 0 := by
  have hu : IsUnit (2:ZMod p) := by
    simpa only [Nat.cast_ofNat] using
      (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_two_left.mpr E.odd)
  apply hu.mul_right_inj.mp
  rw [two_mul,mul_zero,← moment_zero,moment_swap j 0]
  nth_rw 1 [moment_swap 0 j]
  rw [moment_eq,moment_eq,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib]
  apply sum_eq_zero
  intro z hz
  have hm := (Nat.mem_divisorsAntidiagonal.mp hz).1
  have hx : z.1.Coprime p := Nat.Coprime.of_dvd_left ⟨z.2,hm.symm⟩ hc
  simpa only [pow_zero,mul_one,one_mul,Nat.cast_pow] using
    E.cancel hj hd (show ((z.1*z.2:ℕ):ZMod p) = -1 by rw [hm,hv]) hx

theorem all_sigma_zero (h : ∀ j, Odd j → (sigma j n:ZMod p) = 0) (hs : Odd s) :
    (num s n:ZMod p) = 0 := by
  have ht : (moment s 2 n:ZMod p) = 0 := by
    by_cases he : s = 1
    · rw [he,moment_s2_first,Nat.cast_mul,h _ odd_one,mul_zero]
    obtain ⟨i,hi⟩ := hs
    rw [moment_s2 (by omega),Nat.cast_mul,h _ (show Odd (s-2) from ⟨i-1,by omega⟩),mul_zero]
  rw [cast_num,moment_zero,moment_zero,moment_shift,Nat.cast_mul,ht,h _ hs,
    h _ (hs.add_even even_two)]
  ring

theorem Separators.on (G : Separators S Q) (H : Panel k S) (hp : p ∈ S)
    (R : Reduced A B (commonCore Q S) a 1 C) (ha : p ∣ a)
    (hc : (C:ZMod p) = -1) (X : ℕ) : Estar p A B X = 1 := by
  have E := H.good p hp
  have h5 : 5 ≤ p := by have := (E.bound H.six).2.1;omega
  apply le_antisymm (G.upper H hp R X)
  apply (order_ge E.prime (joint_pos R.pos B X)).mpr
  rw [dvd_joint_iff R.pos]
  intro s hs
  rw [g_pp R.pos E.prime hs,cost_large E.prime h5,zero_add,pow_one]
  intro n hn
  obtain ⟨_,v,_,rfl,he,_⟩ := R.index.mp hn
  have hv : (v:ZMod p) = -1 := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (he.of_dvd ha)).trans hc
  have hu : v.Coprime a := he.gcd_eq.trans R.cop
  rw [← cast_zero_iff]
  apply all_sigma_zero _ hs
  intro j hj
  rw [sigma_mul _ (R.fixed.coprime hu),Nat.cast_mul]
  by_cases hd : halfOrder p ∣ j
  · rw [E.sigma_cancel hj hd hv (Nat.Coprime.of_dvd_right ha hu),mul_zero]
  · rw [G.zero H hp hj hd,zero_mul]

theorem Separators.off (G : Separators S Q) (H : Panel k S) (hp : p ∈ S)
    (R : Reduced A B (commonCore Q S) a 1 C) (ha : Part p a 1 r)
    (hc : (C:ZMod p) = 1) (X : ℕ) : Estar p A B X = 0 := by
  have E := H.good p hp
  have h5 : 5 ≤ p := by have := (E.bound H.six).2.1;omega
  letI : Fact p.Prime := ⟨E.prime⟩
  obtain ⟨hs,hs3,he⟩ := E.separates H.six
  let s := separating p
  have hh (i : ℕ) (hi : Odd i) (hi' : i < halfOrder p) :
      (sigma i (commonCore Q S):ZMod p) = 0 :=
    G.zero H hp hi (fun h => (not_le_of_gt hi') (Nat.le_of_dvd hi.pos h))
  have hI : (num s (commonCore Q S):ZMod p) ≠ 0 := by
    have h' : Odd (s-2) := by obtain ⟨i,hi⟩ := hs;unfold s;exact ⟨i-1,by omega⟩
    have hs' : s+2 = halfOrder p := he
    rw [cast_num,moment_zero,moment_zero,moment_s2 (by unfold s;omega),moment_shift,
      Nat.cast_mul,Nat.cast_mul,hh s hs (by omega),hh (s-2) h' (by omega),hs',
      mul_zero,zero_sub,neg_zero,zero_sub,add_zero,neg_ne_zero,ne_eq,cast_zero_iff]
    intro hd
    have ho := (order_ge E.prime (sigma_pos R.up (halfOrder p)) (e:=1)).mpr
      (by rw [pow_one];exact hd)
    rw [G.half H hp] at ho
    omega
  apply padicValNat.eq_zero_of_not_dvd
  intro h
  have hg : p^1 ∣ g (separating p) A B X := by rw [pow_one];exact h.trans (joint_dvd_g R.pos hs)
  rw [single_local R E.prime (ha.pos_dvd (by decide)) hs,
    cost_large E.prime h5,zero_add] at hg
  have ht := hg.K_fixed E.prime R.ap ha R.cop (Nat.coprime_one_left p)
    (show 1 ≡ C [MOD p^1] from by rw [pow_one,← ZMod.natCast_eq_natCast_iff,Nat.cast_one,hc])
    (Nat.coprime_one_left p)
  have ht' : K s (commonCore Q S) (1:ZMod p) (1*1) = 0 := by
    simpa only [Nat.cast_one,one_mul] using K_map (show p ∣ p^1 by rw [pow_one]) ht
  rw [K_eq,one_pow,one_mul,P_self,F,W_at_one,mul_eq_zero] at ht'
  have hu : IsUnit (2:ZMod p) := by
    simpa only [Nat.cast_ofNat] using
      (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_two_left.mpr E.odd)
  exact ht'.elim hu.ne_zero hI

end Detector
