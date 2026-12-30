import Detectors.Upper94208

/-!
# Arithmetic lower bounds for the two progressions of step 94208
-/
namespace Detector
open Finset
variable {r s v j : ℕ}

theorem reduced94208 (hr : r = 3072 ∨ r = 7168) :
    Reduced 94208 r 1024 92 1 (r/1024) := by
  have hs : Supported 1024 92 := fixed_of_power Nat.prime_two (by decide : 2 ∣ 92) 10
  rcases hr with rfl|rfl <;>
    exact ⟨by decide,by decide,by decide,rfl,by decide,hs,by decide,by decide⟩

theorem fixed32_1024 : Pass (fixedList 1024 5 3 5) 1 32 := by
  rw [pass_fixed]
  intro i hi j hj
  rw [K_first,show 1024 = 2^10 by decide,two_sigma_one,
    two_sigma_three (by decide) (by decide),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    Nat.cast_ofNat,show (2:ZMod 32)^10 = 0 by decide]
  exact (show ∀ i : Fin 6, ∀ j : Fin 4,
    (2*0-1:ZMod 32)*((1+0^2*(3*5^j.val)^2)*((5^i.val)^4+(5^i.val)^2*(3*5^j.val)) -
    0*((5^i.val)^2*(3*5^j.val)^2+(5^i.val)^4*(3*5^j.val))) -
    9*((5^i.val)^6+(3*5^j.val)^3) = 0 by decide) ⟨i,hi⟩ ⟨j,hj⟩

theorem lower94208_two (hr : r = 3072 ∨ r = 7168) (X : ℕ) : 16 ∣ g 1 94208 r X := by
  have H := reduced94208 hr
  rw [dvd_g_iff H.pos odd_one]
  intro n hn
  obtain ⟨_,v,_,rfl,ht,_⟩ := H.index.mp hn
  have hu : v.Coprime 92 := ht.gcd_eq.trans H.cop
  have hv : v ≡ 3 [MOD 4] := (ht.of_dvd (by decide : 4 ∣ 92)).trans
    (by rcases hr with rfl|rfl <;> decide)
  rw [show 16 = 2^4 by decide,b_pp Nat.prime_two odd_one,cost_two_first,← cast_zero_iff]
  apply num_zero _ (H.fixed.coprime hu)
  · intro x y h
    have hxy : x*y ≡ 3 [MOD 4] := h ▸ hv
    have hc := class_unit (show 0 < 2 by decide) (by decide : Nat.Coprime 3 2) hxy
    exact fixed_pair Nat.prime_two (show Part 2 4 2 1 from ⟨rfl,by decide⟩)
      (by decide : Nat.Coprime 3 4) (by decide) (fun _ => le_rfl) gen2 fixed32_1024
      (Nat.coprime_mul_iff_left.mp hc).1 hxy
  · intro z he
    exact (no_square_mod (dvd_refl 4) (by decide : ∀ z : ZMod 4, z*z ≠ (↑(3:ℕ):ZMod 4))
      z (by rw [one_mul,he];exact hv)).elim

theorem sigma1024_small (hj : ¬ 11 ∣ j) : (sigma j 1024:ZMod 23) = 0 := by
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  have ho : orderOf (2:ZMod 23) = 11 :=
    (orderOf_eq_iff (by decide : 0 < 11)).mpr
      ⟨by decide,fun i hi hi' => by interval_cases i <;> decide⟩
  have hn : (2:ZMod 23)^j ≠ 1 := fun h =>
    hj (ho ▸ orderOf_dvd_iff_pow_eq_one.mpr h)
  have he := sigma_geom (R:=ZMod 23) Nat.prime_two j 10
  rw [Nat.cast_ofNat,← mul_pow,show (2:ZMod 23)*2^10 = 1 by decide,one_pow,sub_self] at he
  rw [show 1024 = 2^10 by decide]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn.symm)

theorem complementary23 {x y : ℕ} (hj : Odd j) (hd : 11 ∣ j)
    (ht : (x:ZMod 23)*y = 7) (hx : x.Coprime 23) :
    (x:ZMod 23)^j+(y:ZMod 23)^j = 0 := by
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  have h0 : ((x:ZMod 23)^j)^2 = 1 := by
    have hu := ((ZMod.isUnit_iff_coprime _ _).mpr hx).ne_zero
    have h22 : (x:ZMod 23)^22 = 1 := ZMod.pow_card_sub_one_eq_one hu
    obtain ⟨k,rfl⟩ := hd
    rw [← pow_mul,show 11*k*2 = 22*k by omega,pow_mul,h22,one_pow]
  have h1 : (x:ZMod 23)^j*(y:ZMod 23)^j = -1 := by
    obtain ⟨k,hk⟩ := hd
    have hk' : Odd k := by obtain ⟨l,hl⟩ := hj;exact ⟨k/2,by omega⟩
    rw [← mul_pow,ht,hk,pow_mul,show (7:ZMod 23)^11 = -1 by decide,hk'.neg_one_pow]
  apply (((ZMod.isUnit_iff_coprime _ _).mpr hx).pow j).mul_right_inj.mp
  rw [mul_add,← sq,h0,h1,add_neg_cancel,mul_zero]

theorem sigma7_small (hj : Odd j) (hd : 11 ∣ j) (hv : (v:ZMod 23) = 7)
    (hc : v.Coprime 23) : (sigma j v:ZMod 23) = 0 := by
  have hu : IsUnit (2:ZMod 23) := (ZMod.isUnit_iff_coprime 2 23).mpr (by decide)
  apply hu.mul_right_inj.mp
  rw [two_mul,mul_zero,← moment_zero,moment_swap j 0]
  nth_rw 1 [moment_swap 0 j]
  rw [moment_eq,moment_eq,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib]
  apply sum_eq_zero
  intro z hz
  have hm := (Nat.mem_divisorsAntidiagonal.mp hz).1
  have hx : z.1.Coprime 23 := Nat.Coprime.of_dvd_left ⟨z.2,hm.symm⟩ hc
  simpa only [pow_zero,mul_one,one_mul,Nat.cast_pow] using
    complementary23 (y:=z.2) hj hd (by rw [← Nat.cast_mul,hm,hv]) hx

theorem lower94208_23 (X : ℕ) : 23 ∣ joint 94208 7168 X := by
  have H : Reduced 94208 7168 1024 92 1 7 := reduced94208 (r:=7168) (.inr rfl)
  have hp : Nat.Prime 23 := by decide
  rw [dvd_joint_iff H.pos]
  intro s hs
  rw [← pow_one 23,g_pp H.pos hp hs,cost_large hp (by decide),zero_add,pow_one]
  intro n hn
  obtain ⟨_,v,_,rfl,he,_⟩ := H.index.mp hn
  have hv : (v:ZMod 23) = 7 :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (he.of_dvd (by decide : 23 ∣ 92))
  have hu : v.Coprime 92 := he.gcd_eq.trans H.cop
  rw [← cast_zero_iff]
  apply all_sigma_zero _ hs
  intro j hj
  rw [sigma_mul _ (H.fixed.coprime hu),Nat.cast_mul]
  by_cases hd : 11 ∣ j
  · rw [sigma7_small hj hd hv (Nat.Coprime.of_dvd_right (by decide : 23 ∣ 92) hu),mul_zero]
  rw [sigma1024_small hd,zero_mul]

theorem exact94208 (hs : Odd s) (hl : s ≤ 9) (hr : r = 3072 ∨ r = 7168) (X : ℕ) :
    g s 94208 r X = targetFour s r := by
  apply Nat.dvd_antisymm (upper94208 hs hl hr X)
  by_cases h : s = 9
  · subst s
    rcases hr with rfl | rfl
    · exact one_dvd _
    exact (lower94208_23 X).trans (joint_dvd_g (by decide) hs)
  have H := lower2047 (reduced94208 hr) hs
    (by obtain ⟨i,hi⟩ := hs;omega) X
  rw [targetFour,if_neg h]
  split
  · subst s
    exact (show Nat.Coprime 16 2047 by decide).mul_dvd_of_dvd_of_dvd
      (lower94208_two hr X) H
  exact H

theorem table94208 (hr : r = 3072 ∨ r = 7168) (X : ℕ) :
    G 6 94208 r X = 32752 ∧ G 8 94208 r X = 2047 ∧ G 10 94208 r X = 2047 ∧
    G 12 94208 r X = 2047 ∧ G 14 94208 r X = (if r = 3072 then 1 else 23) ∧
    joint 94208 r X = (if r = 3072 then 1 else 23) := by
  have hj : g 9 94208 r X = (if r = 3072 then 1 else 23) :=
    exact94208 (s:=9) (by decide) le_rfl hr X
  refine ⟨exact94208 (s:=1) (by decide) (by decide) hr X,
    exact94208 (s:=3) (by decide) (by decide) hr X,
    exact94208 (s:=5) (by decide) (by decide) hr X,
    exact94208 (s:=7) (by decide) (by decide) hr X,hj,?_⟩
  apply Nat.dvd_antisymm ((joint_dvd_g (by decide) (show Odd 9 by decide)).trans (dvd_of_eq hj))
  rcases hr with rfl|rfl
  · exact one_dvd _
  exact lower94208_23 X

end Detector
