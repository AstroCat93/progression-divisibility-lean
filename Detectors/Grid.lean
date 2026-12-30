import Detectors.Differences
import Detectors.Reduction

/-!
# Testing at fixed products

K is the polynomial obtained by clearing the denominator in a complementary
pair at fixed product. The CRT lemma permits tests on the full local unit group,
even when the step involves several primes.
-/
namespace Detector
open Finset

variable {R : Type*} [CommRing R] {s h p a o C Q M w v x y t : ℕ}

def K (s h : ℕ) (x T : R) : R :=
  ((moment s 0 h : R) + moment (s+2) 2 h * T^2) * (x^(2*s+2) + x^2*T^s) -
  moment s 2 h * (x^(2*s)*T^2 + x^4*T^s) -
  moment (s+2) 0 h * (x^(2*s+4) + T^(s+2))

theorem K_eq (s h : ℕ) (x y : R) : K s h x (x*y) = x^(s+2)*P s h x y := by
  unfold K P W
  ring

theorem P_map (hd : M ∣ Q) (hP : P s h (x : ZMod Q) y = 0) :
    P s h (x : ZMod M) y = 0 := by
  simpa only [P,W,map_one,map_zero,map_add,map_sub,map_mul,map_pow,map_natCast] using
    congrArg (ZMod.castHom hd (ZMod M)) hP

theorem F_map (hd : M ∣ Q) (hF : F s h (x : ZMod Q) = 0) :
    F s h (x : ZMod M) = 0 := by
  simpa only [F,W,map_one,map_zero,map_add,map_sub,map_mul,map_pow,map_natCast] using
    congrArg (ZMod.castHom hd (ZMod M)) hF

theorem K_map (hd : M ∣ Q) (hK : K s h (x : ZMod Q) t = 0) :
    K s h (x : ZMod M) t = 0 := by
  simpa only [K,map_one,map_zero,map_add,map_sub,map_mul,map_pow,map_natCast] using
    congrArg (ZMod.castHom hd (ZMod M)) hK

theorem inv_rep {m : ℕ} (hm : 0 < m) (hx : x.Coprime m) :
    ∃ y, y.Coprime m ∧ x*y ≡ 1 [MOD m] := by
  have ht : ∃ y, x*y ≡ 1 [MOD m] := by
    rcases Nat.eq_or_lt_of_le hm with he | h
    · exact ⟨1,by subst m; exact Nat.modEq_one⟩
    obtain ⟨y,hy⟩ := Nat.exists_mul_emod_eq_one_of_coprime hx h
    exact ⟨y,hy.trans (Nat.mod_eq_of_lt h).symm⟩
  obtain ⟨y,hy⟩ := ht
  exact ⟨y,(Nat.coprime_mul_iff_left.mp
    (show (x*y).Coprime m from hy.gcd_eq.trans (Nat.coprime_one_left _))).2,hy⟩

theorem unit_lift (hp : p.Prime) (ha : 0 < a) (hx : x.Coprime p) (w : ℕ) :
    ∃ b, b.Coprime (a*p^w) ∧ b ≡ x [MOD p^w] := by
  obtain ⟨f,r,hr⟩ := exists_part hp ha
  obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder (hr.unit.symm.pow_left (f+w)) x 1
  have hb1 : b.Coprime (p^(f+w)) := hb.gcd_eq.trans (hx.pow_right _)
  have hb2 : b.Coprime r := hb'.gcd_eq.trans (Nat.coprime_one_left _)
  refine ⟨b,?_,hb.of_dvd (pow_dvd_pow p (by omega))⟩
  rw [hr.eq, mul_right_comm, ← pow_add]
  exact hb1.mul_right hb2

theorem Tests.K (H : Tests s h a o C (p^w)) (hp : p.Prime) (ha : 0 < a)
    (ht : t.Coprime (a*p^w)) (he : o*t ≡ C [MOD a]) (hx : x.Coprime p) :
    Detector.K s h (x : ZMod (p^w)) t = 0 := by
  obtain ⟨b,hb,hm⟩ := unit_lift hp ha hx w
  obtain ⟨c,hc,hbc⟩ := inv_rep (mul_pos ha (pow_pos hp.pos _)) hb
  have hbct : b*(c*t) ≡ t [MOD a*p^w] := by
    rw [← mul_assoc]
    simpa only [one_mul] using hbc.mul_right t
  have hP := H.1 b (c*t) hb (Nat.coprime_mul_iff_left.mpr ⟨hc,ht⟩)
    ((((hbct.of_dvd (dvd_mul_right _ _))).mul_left o).trans he)
  rw [← (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm,
    ← (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hbct.of_dvd (dvd_mul_left _ _)),
    Nat.cast_mul b, K_eq, hP, mul_zero]

theorem pair_of_K (hx : x.Coprime Q) (hK : K s h (x : ZMod Q) (↑(x*y) : ZMod Q) = 0) :
    P s h (x : ZMod Q) y = 0 := by
  rw [Nat.cast_mul, K_eq] at hK
  exact (((ZMod.isUnit_iff_coprime x Q).mpr hx).pow (s+2)).mul_right_inj.mp
    (hK.trans (mul_zero _).symm)

theorem Tests.K_free (H : Tests s h a o C (p^w)) (hp : p.Prime) (ha : 0 < a)
    (hpa : ¬p ∣ a) (ho : o.Coprime a) (hc : C.Coprime a)
    (ht : t.Coprime p) (hx : x.Coprime p) :
    Detector.K s h (x : ZMod (p^w)) t = 0 := by
  obtain ⟨i,hi,hoi⟩ := inv_rep ha ho
  obtain ⟨T,hT,hT'⟩ := Nat.chineseRemainder
    (hp.coprime_pow_of_not_dvd (m := w) hpa) (i*C) t
  have hTa : T.Coprime a := hT.gcd_eq.trans (Nat.coprime_mul_iff_left.mpr ⟨hi,hc⟩)
  have hTp : T.Coprime (p^w) := hT'.gcd_eq.trans (ht.pow_right _)
  have he : o*T ≡ C [MOD a] := by
    apply (hT.mul_left o).trans
    rw [← mul_assoc]
    simpa only [one_mul] using hoi.mul_right C
  rw [← (ZMod.natCast_eq_natCast_iff _ _ _).mpr hT']
  exact H.K hp ha (hTa.mul_right hTp) he hx

theorem Tests.K_fixed {f r : ℕ} (H : Tests s h a 1 C (p^w)) (hp : p.Prime)
    (ha : 0 < a) (hl : Part p a f r) (hc : C.Coprime a)
    (ht : t.Coprime p) (he : t ≡ C [MOD p^f]) (hx : x.Coprime p) :
    Detector.K s h (x : ZMod (p^w)) t = 0 := by
  obtain ⟨T,hT,hT'⟩ := Nat.chineseRemainder (hl.unit.pow_right (f+w)) C t
  have hm : T ≡ C [MOD a] := by
    rw [hl.eq]
    exact (Nat.modEq_and_modEq_iff_modEq_mul (hl.unit.symm.pow_left _)).mp
      ⟨(hT'.of_dvd (pow_dvd_pow p (by omega))).trans he,hT⟩
  have hm' := hT'.of_dvd (pow_dvd_pow p (show w ≤ f+w by omega))
  have hTa : T.Coprime a := hm.gcd_eq.trans hc
  have hTp : T.Coprime (p^w) := hm'.gcd_eq.trans (ht.pow_right _)
  rw [← (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm']
  exact H.K hp ha (hTa.mul_right hTp) (by simpa using hm) hx

theorem Tests.K_small {b : ℕ} (H : Tests s h a o C (p^w)) (hp : p.Prime)
    (ha : 0 < a) (ht : t.Coprime a) (ht' : t.Coprime p)
    (he : o*t ≡ C [MOD a]) (hb : b ≤ w) (hx : x.Coprime p) :
    Detector.K s h (x : ZMod (p^b)) t = 0 := by
  exact K_map (pow_dvd_pow _ hb) (H.K hp ha (ht.mul_right (ht'.pow_right _)) he hx)

end Detector
