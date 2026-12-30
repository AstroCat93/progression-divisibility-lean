import Detectors.LineFormula
import Detectors.Refinement

/-!
# Restrictions imposed by an exact power of two
-/
namespace Detector
open Finset

variable {R : Type*} [CommRing R] {r n s e a b j A U L C X k : ℕ} {B : ℤ}

/-- Every common divisor of the odd divisor sums must divide the indicated
multiple of the proposed joint value. -/
def Compatible (U a : ℕ) : Prop :=
  ∀ M : ℕ, (∀ s, Odd s → M ∣ sigma s U) → M ∣ 24 * 2^a

theorem common_coordinates (h : ∀ s, Odd s → n ∣ sigma s U) (hs : Odd s) :
    Coordinates s U n := by
  rw [coordinates_iff hs,dvd_gamma]
  refine ⟨h _ hs,h _ (hs.add_even even_two),fun hn => dvd_mul_of_dvd_right (h _ ?_) _⟩
  obtain ⟨i,hi⟩ := hs
  exact ⟨i-1,by omega⟩

theorem Reduced.compatible (H : Reduced A B U n L C) (he : joint A B X = 2^a) :
    Compatible U a := by
  intro M hM
  rw [← he]
  have aux (p k : ℕ) (hp : p.Prime) (hd : p^k ∣ M) : p^k ∣ 24*joint A B X := by
    have hd' : 0 < p^k := pow_pos hp.pos _
    rw [← div_gcd_dvd_iff hd']
    apply (dvd_joint_iff H.pos).mpr
    intro s hs
    apply (dvd_g_iff H.pos hs).mpr
    intro t ht
    rw [div_gcd_dvd_iff hd']
    obtain ⟨_,m,_,rfl,hc,_⟩ := H.index.mp ht
    have hu := H.fixed.coprime (show m.Coprime n from hc.gcd_eq.trans H.cop)
    have hm : M ∣ num s (U*m) := by
      obtain ⟨h1,h2,h3,h4⟩ := common_coordinates hM hs
      rw [← cast_zero_iff, cast_num]
      simp only [moment_mul _ _ hu,Nat.cast_mul,(cast_zero_iff _ _).mpr h1,
        (cast_zero_iff _ _).mpr h2,(cast_zero_iff _ _).mpr h3,(cast_zero_iff _ _).mpr h4,
        zero_mul,sub_zero,add_zero]
    rw [← den_mul_b hs] at hm
    exact hd.trans (hm.trans (mul_dvd_mul (den_dvd_24 s) (dvd_refl _)))
  exact (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr aux

theorem Compatible.left (h : Compatible (a*b) e) (hc : a.Coprime b) : Compatible a e := by
  intro M hM
  apply h M
  intro s hs
  rw [sigma_mul _ hc]
  exact dvd_mul_of_dvd_left (hM _ hs) _

theorem Compatible.right (h : Compatible (a*b) e) (hc : a.Coprime b) : Compatible b e := by
  rw [mul_comm] at h
  exact h.left hc.symm

theorem block_shift (x : R) (m n : ℕ) (hz : ∑ i ∈ range m, x^i = 0) (k : ℕ) :
    ∑ i ∈ range (n+m*k),x^i = ∑ i ∈ range n,x^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← add_assoc,sum_range_add,ih]
    simp only [pow_add,← mul_sum,hz,mul_zero,add_zero]

theorem odd_input_factor (hr : r.Prime) (hj : Odd j) (hs : Odd s) :
    r+1 ∣ sigma s (r^j) := by
  obtain ⟨k,hk⟩ := hj
  have hm : (r:ZMod (r+1)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add,Nat.cast_one] using ZMod.natCast_self (r+1)
  have hz : ∑ i ∈ range 2, ((r:ZMod (r+1))^s)^i = 0 := by
    rw [hm,hs.neg_pow]
    simp [sum_range_succ]
  rw [← cast_zero_iff,sigma_pp _ hr,Nat.cast_sum,show j+1 = 0+2*(k+1) by omega]
  simp only [Nat.cast_pow,block_shift _ _ _ hz,range_zero,sum_empty]

theorem fourth_input_factor (hr : r.Prime) (hj : 4 ∣ j+1) (hs : Odd s) :
    r^2+1 ∣ sigma s (r^j) := by
  obtain ⟨k,hk⟩ := hj
  have hm : (r:ZMod (r^2+1))^2 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one (R := ZMod (r^2+1)),← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_self]
  have hz : ∑ i ∈ range 4, ((r:ZMod (r^2+1))^s)^i = 0 := by
    have hx : ((r:ZMod (r^2+1))^s)^2 = -1 := by
      rw [← pow_mul,mul_comm,pow_mul,hm,hs.neg_pow,one_pow]
    rw [show 4 = 2+2 by rfl,sum_range_add]
    simp only [pow_add,hx,neg_one_mul,sum_neg_distrib,add_neg_cancel]
  rw [← cast_zero_iff,sigma_pp _ hr,Nat.cast_sum,show j+1 = 0+4*k by omega]
  simp only [Nat.cast_pow,block_shift _ _ _ hz,range_zero,sum_empty]

theorem no_fourth (hr : r.Prime) (ho : Odd r) (h : Compatible (r^j) a) :
    ¬4 ∣ j+1 := by
  intro hd
  have hm := h _ (fun _ hs => fourth_input_factor hr hd hs)
  have hc : Nat.Coprime (r^2+1) 3 := by
    apply Nat.coprime_comm.mpr
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    rw [← cast_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    exact (show ∀ x:ZMod 3, x^2+1 ≠ 0 by decide) _
  rw [show 24 = 3*2^3 by decide,mul_assoc,hc.dvd_mul_left,← pow_add] at hm
  obtain ⟨i,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
  obtain ⟨z,hz⟩ := odd_sq_eight ho
  have h2 : 2 ≤ i := by
    by_contra hi
    have hlt : 2^i ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    have hr2 := hr.two_le
    nlinarith
  have h4 : 4 ∣ r^2+1 := he.symm ▸ pow_dvd_pow 2 h2
  omega

theorem odd_three_equiv (hr : r.Prime) (ho : Odd r) (hj : j%4 = 1) :
    sigma 3 (r^j) ≡ r+1 [MOD 2*(r+1)] := by
  let q := 2*(r+1)
  have hx : (r:ZMod q)^2 = 1 := large_square ho
  have hn : (r:ZMod q)^3 = r := unit_odd_pow hx (by decide)
  have hz : ∑ i ∈ range 4, (r:ZMod q)^i = 0 := by
    have hm : (2:ZMod q)*(r+1) = 0 := by
      rw [← Nat.cast_one (R := ZMod q),← Nat.cast_add,← Nat.cast_ofNat (n := 2),
        ← Nat.cast_mul,ZMod.natCast_self]
    rw [show 4 = 2+2 by rfl,sum_range_add]
    simp only [pow_add,hx,one_mul]
    rw [sum_range_succ,sum_range_succ,range_zero,sum_empty]
    linear_combination hm
  rw [← ZMod.natCast_eq_natCast_iff,sigma_pp _ hr,Nat.cast_sum,show j+1 = 2+4*(j/4) by omega]
  simp only [Nat.cast_pow,hn,block_shift _ _ _ hz]
  simp [sum_range_succ,add_comm]

theorem odd_three_order (hr : r.Prime) (ho : Odd r) (hj : j%4 = 1) :
    padicValNat 2 (sigma 3 (r^j)) = padicValNat 2 (r+1) := by
  have h := odd_three_equiv hr ho hj
  have h0 := (order_eq Nat.prime_two (Nat.succ_pos r)).mp rfl
  have hd := mul_dvd_mul (dvd_refl 2) h0.1
  rw [← pow_succ'] at hd
  rw [order_eq Nat.prime_two (sigma_pos (pow_pos hr.pos _) _),
    h.dvd_iff (dvd_mul_of_dvd_right h0.1 _),h.dvd_iff hd]
  exact h0

theorem even_three_order (hr : r.Prime) (ho : Odd r) (hj : Even j) :
    padicValNat 2 (sigma 3 (r^j)) = 0 := by
  have hm : r ≡ 1 [MOD 2] := by
    obtain ⟨v,hv⟩ := ho
    rw [hv];simp [Nat.ModEq,Nat.add_mod]
  have h := prime_power_scales hr hm (Nat.succ_pos j) 3 0
  rw [Nat.succ_sub_one,moment_zero] at h
  have he : (↑(j+1):ZMod 2) = 1 := by
    obtain ⟨v,hv⟩ := hj
    rw [hv,Nat.cast_add,Nat.cast_add,Nat.cast_one,← two_mul,
      show (2:ZMod 2) = 0 by decide,zero_mul,zero_add]
  apply padicValNat.eq_zero_of_not_dvd
  rw [← cast_zero_iff,h,he]
  decide

end Detector
