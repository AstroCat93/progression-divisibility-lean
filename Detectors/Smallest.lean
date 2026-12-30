import Detectors.Sufficient
import Detectors.BoundChecks

/-!
# The first composite-step failure at a step prime

The finite upper witnesses are used only after the necessary condition
on a second prime has been proved. All lower bounds and extensions to
arbitrary tails and weights are analytic.
-/
namespace Detector
variable {A p q X r : ℕ} {B : ℤ}

theorem small_check (hp : p.Prime) (hq : q.Prime) (hneq : q ≠ p)
    (ha : 0 < A) (hm : A ≤ 208) (hd : p*q^2 ∣ A) (hr : r < A) (hb : q ∣ r) :
    boundedSample A r p = true := by
  have ht := (Nat.le_of_dvd ha hd).trans hm
  have hl : q^2 ≤ 104 := by nlinarith [Nat.mul_le_mul_right (q^2) hp.two_le]
  have hq' : q ≤ 10 := by nlinarith
  have hp' : p < 53 := by
    have h4 : 4 ≤ q^2 := Nat.pow_le_pow_left hq.two_le 2
    nlinarith
  have hprime : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 :=
    (show ∀ u : Fin 11, u.val.Prime → u.val = 2 ∨ u.val = 3 ∨ u.val = 5 ∨ u.val = 7 by
      decide) ⟨q,by omega⟩ hq
  have hh : checkOther q = true := by
    rcases hprime with rfl | rfl | rfl | rfl
    · exact checked_other2
    · exact checked_other3
    · exact checked_other5
    · exact checked_other7
  rw [checkOther,List.all_eq_true] at hh
  have h := hh p (List.mem_range.mpr hp')
  rw [if_pos ⟨hp,Ne.symm hneq⟩,checkPair,List.all_eq_true] at h
  obtain ⟨a,ha'⟩ := hd
  obtain ⟨j,rfl⟩ := hb
  have hv : 0 < a := Nat.pos_of_mul_pos_left (ha' ▸ ha : 0 < p*q^2*a)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  have hi : i < 208/(p*q^2) := by
    rw [Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (Nat.mul_pos hp.pos (pow_pos hq.pos _)),
      mul_comm,← ha']
    exact hm
  have hj : j < p*q*(i+1) := by
    rw [← Nat.mul_lt_mul_left hq.pos]
    rw [ha'] at hr
    rw [Nat.succ_eq_add_one i] at hr
    convert hr using 1
    ring
  have h' := h i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at h'
  rw [ha']
  exact h' j (List.mem_range.mpr hj)

theorem small_necessary (hp : p.Prime) (ha : 0 < A) (hm : A ≤ 208) (hd : p ∣ A)
    (hr : r < A)
    (hf : Estar p A r X ≠ min (E p 6 A r X) (E p 10 A r X)) :
    A = 208 ∧ p = 13 ∧ (r = 56 ∨ r = 88) := by
  obtain ⟨q,hq,hneq,hv,ha'⟩ := failure_requires hp ha hf
  rw [Int.natAbs_natCast] at hv ha'
  have hb : q ∣ r := by
    have h := (pow_dvd_pow q (show 1 ≤ padicValNat q r from hv)).trans pow_padicValNat_dvd
    rwa [pow_one] at h
  have hh : q^2 ∣ A := (order_ge hq ha).mp (by omega)
  have hc : p.Coprime (q^2) := ((Nat.coprime_primes hp hq).mpr (Ne.symm hneq)).pow_right 2
  exact sample_implies hp ha hd (small_check hp hq hneq ha hm
    (hc.mul_dvd_of_dvd_of_dvd hd hh) hr hb) hf

/-- The supplement's minimality statement, including uniqueness at step
208 up to congruence of the signed shift. The prime must divide the step. -/
theorem first_failure (hp : p.Prime) (ha : 0 < A) (hm : A ≤ 208) (hd : p ∣ A)
    (B : ℤ) (X : ℕ) :
    Estar p A B X ≠ min (E p 6 A B X) (E p 10 A B X) ↔
      A = 208 ∧ p = 13 ∧ (B ≡ 56 [ZMOD 208] ∨ B ≡ 88 [ZMOD 208]) := by
  constructor
  · intro hf
    let r := (B%A).toNat
    have hr : r < A := (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr
      (Int.emod_lt_of_pos _ (by omega))
    have he : B ≡ r [ZMOD (A:ℤ)] := by
      rw [show (r:ℤ) = B%A from Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
      exact (Int.mod_modEq _ _).symm
    unfold Estar E G at hf
    rw [joint_congr he,g_congr he,g_congr he] at hf
    obtain ⟨hA,hp',hh⟩ := small_necessary hp ha hm hd hr hf
    refine ⟨hA,hp',?_⟩
    subst A
    rcases hh with h | h
    · left;rw [h] at he;exact he
    · right;rw [h] at he;exact he
  · rintro ⟨rfl,rfl,hh⟩
    obtain ⟨t,he,ht⟩ : ∃ t : ℤ, B ≡ t [ZMOD ↑(208:ℕ)] ∧ (t = 56 ∨ t = 88) := by
      rcases hh with h|h
      · exact ⟨56,h,.inl rfl⟩
      · exact ⟨88,h,.inr rfl⟩
    have ⟨h1,h5,_,h0⟩ := counter208 ht X
    unfold E Estar G at *
    rw [joint_congr he,g_congr he,g_congr he,h1,h5,h0]
    decide

end Detector
