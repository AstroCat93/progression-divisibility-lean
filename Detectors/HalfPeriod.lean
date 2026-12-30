import Detectors.AuxProduct

/-!
# Exact local orders of the auxiliary divisor sums
-/
namespace Detector
open Finset
variable {p q k j v n h e : ℕ} {S : Finset ℕ} {Q : ℕ → ℕ}

theorem pow_dvd_one (hx : 0 < q) : p ∣ q^j - 1 ↔ (q:ZMod p)^j = 1 := by
  rw [← cast_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ hx),Nat.cast_one,Nat.cast_pow,
    sub_eq_zero]

theorem sigma_geom_nat (hq : q.Prime) (hh : 0 < h) (j : ℕ) :
    sigma j (q^(h-1)) * (q^j - 1) = (q^h)^j-1 := by
  rw [sigma_pp _ hq,Nat.sub_add_cancel hh,geom_sum_mul_of_one_le
    (Nat.one_le_pow j q hq.pos),← pow_mul,← pow_mul,mul_comm]

theorem Separator.zero (E : Eligible k p) (H : Separator S p q) (hj : ¬halfOrder p ∣ j) :
    p ∣ sigma j (q^(halfOrder p-1)) := by
  have h : p ∣ sigma j (q^(halfOrder p-1)) * (q^j - 1) := by
    rw [sigma_geom_nat H.prime E.half.2.pos,pow_dvd_one (pow_pos H.prime.pos _),
      Nat.cast_pow,H.pow_half,one_pow]
  exact (E.prime.dvd_mul.mp h).resolve_right (by rw [pow_dvd_one H.prime.pos,H.full];exact hj)

theorem Separator.half (E : Eligible k p) (H : Separator S p q) :
    (sigma (halfOrder p) (q^(halfOrder p-1)):ZMod p) = halfOrder p := by
  rw [sigma_pp _ H.prime,Nat.sub_add_cancel E.half.2.pos]
  simp [Nat.cast_sum,Nat.cast_pow,H.pow_half]

def beta (p q : ℕ) := padicValNat p (q^halfOrder p-1)

theorem Separator.principal (E : Eligible k p) (H : Separator S p q) :
    Principal p (q^halfOrder p) (beta p q) := by
  have hq := Nat.one_lt_pow E.half.2.pos.ne' H.prime.one_lt
  have hd := (pow_dvd_one H.prime.pos).mpr H.pow_half
  have ho : 1 ≤ beta p q := (order_ge E.prime (tsub_pos_of_lt hq)).mpr (by rw [pow_one];exact hd)
  exact ⟨ho,fun h => by have := E.residue;omega,hq,rfl⟩

theorem Separator.early (E : Eligible k p) (hk : 6 ≤ k) (H : Separator S p q)
    (hj : 0 < j) (hjs : j < halfOrder p) :
    padicValNat p (sigma j (q^(halfOrder p-1))) = beta p q := by
  letI : Fact p.Prime := ⟨E.prime⟩
  have h0 : ¬p ∣ j := fun hd => (not_le_of_gt (hjs.trans (E.bound hk).2.2)) (Nat.le_of_dvd hj hd)
  have h1 : ¬p ∣ q^j-1 := by
    rw [pow_dvd_one H.prime.pos,H.full]
    exact fun h => (not_le_of_gt hjs) (Nat.le_of_dvd hj h)
  have h2 := (H.principal E).lte E.prime hj
  rw [← sigma_geom_nat H.prime E.half.2.pos,padicValNat.mul
    (sigma_pos (pow_pos H.prime.pos _) _).ne'
    (tsub_pos_of_lt (Nat.one_lt_pow hj.ne' H.prime.one_lt)).ne',
    padicValNat.eq_zero_of_not_dvd h1,padicValNat.eq_zero_of_not_dvd h0,
    add_zero,add_zero] at h2
  exact h2

theorem Separators.early (G : Separators S Q) (H : Panel k S) (hp : p ∈ S)
    (hj : Odd j) (hjs : j < halfOrder p) :
    padicValNat p (sigma j (commonCore Q S)) = beta p (Q p) :=
  (G.sigma_val H hp hj).trans ((G p hp).early (H.good p hp) H.six hj.pos hjs)

theorem Separators.zero (G : Separators S Q) (H : Panel k S) (hp : p ∈ S)
    (hj : Odd j) (hn : ¬halfOrder p ∣ j) :
    (sigma j (commonCore Q S):ZMod p) = 0 := by
  rw [G.sigma_eq H hp hj,cast_zero_iff]
  exact (G p hp).zero (H.good p hp) hn

theorem Separators.half (G : Separators S Q) (H : Panel k S) (hp : p ∈ S) :
    padicValNat p (sigma (halfOrder p) (commonCore Q S)) = 0 := by
  have E := H.good p hp
  apply padicValNat.eq_zero_of_not_dvd
  rw [← cast_zero_iff,G.sigma_eq H hp E.half.2,block,(G p hp).half E,cast_zero_iff]
  exact fun hd => (not_le_of_gt (E.bound H.six).2.2) (Nat.le_of_dvd E.half.2.pos hd)

end Detector
