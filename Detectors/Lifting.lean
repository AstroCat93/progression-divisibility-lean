import Detectors.Attainment
import Mathlib.NumberTheory.Multiplicity

/-!
# A common principal-unit lifting lemma and primitive roots

In the odd case we adjust a generator modulo p by a factor 1+p only
when its first lift has order dividing p−1.
-/
namespace Detector

variable {p z f t w x u : ℕ}

theorem two_lte (hz : 1 < z) (h4 : 4 ∣ z - 1) (ht : 0 < t) :
    padicValNat 2 (z^t-1) = padicValNat 2 (z-1) + padicValNat 2 t := by
  have H := Int.two_pow_sub_pow' (x := (z:ℤ)) (y := 1) t (by omega) (by omega)
  have h := Nat.one_lt_pow ht.ne' hz
  rw [← Nat.cast_inj (R := ℕ∞),Nat.cast_add,padicValNat_eq_emultiplicity (by omega),
    padicValNat_eq_emultiplicity (by omega),padicValNat_eq_emultiplicity ht,
    ← Int.natCast_emultiplicity,← Int.natCast_emultiplicity 2 (z-1),
    ← Int.natCast_emultiplicity 2 t,Int.ofNat_sub h.le,Int.ofNat_sub hz.le,
    Int.natCast_pow,Int.natCast_one]
  simpa only [one_pow] using H

structure Principal (p z f : ℕ) : Prop where
  depth : 0 < f
  two : p = 2 → 2 ≤ f
  gt : 1 < z
  exact_order : padicValNat p (z-1) = f

theorem Principal.cong (h : Principal p z f) (hp : p.Prime) :
    z ≡ 1 [MOD p^f] := by
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' h.gt.le,← order_ge hp (tsub_pos_of_lt h.gt),h.exact_order]

theorem Principal.cop (h : Principal p z f) (hp : p.Prime) : z.Coprime p :=
  ((h.cong hp).of_dvd (dvd_pow (dvd_refl _) h.depth.ne')).gcd_eq.trans (Nat.gcd_one_left _)

theorem Principal.lte (h : Principal p z f) (hp : p.Prime) (ht : 0 < t) :
    padicValNat p (z^t-1) = f + padicValNat p t := by
  have hd : p^f ∣ z - 1 := (Nat.modEq_iff_dvd' h.gt.le).mp (h.cong hp).symm
  rw [← h.exact_order]
  by_cases h2 : p = 2
  · subst p
    exact two_lte h.gt ((pow_dvd_pow 2 (h.two rfl)).trans hd) ht
  letI : Fact p.Prime := ⟨hp⟩
  simpa only [one_pow] using padicValNat.pow_sub_pow (hp.odd_of_ne_two h2)
    h.gt ((dvd_pow (dvd_refl p) h.depth.ne').trans hd)
    (hp.coprime_iff_not_dvd.mp (h.cop hp).symm) ht.ne'

theorem principal_one_add (hp : p.Prime) (hf : 0 < f) (h2 : p = 2 → 2 ≤ f) :
    Principal p (1+p^f) f := by
  letI : Fact p.Prime := ⟨hp⟩
  have hz := pow_pos hp.pos f
  refine ⟨hf,h2,by omega,?_⟩
  rw [Nat.add_sub_cancel_left,padicValNat.prime_pow]

theorem principal_cong_iff (h : Principal p z f) (hp : p.Prime) :
    z^t ≡ 1 [MOD p^w] ↔ p^(w-f) ∣ t := by
  by_cases ht : t = 0
  · simp [ht,Nat.ModEq]
  have ht' := Nat.one_lt_pow ht h.gt
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' ht'.le,← order_ge hp (tsub_pos_of_lt ht'),
    h.lte hp (Nat.pos_of_ne_zero ht),← order_ge hp (Nat.pos_of_ne_zero ht)]
  omega

theorem field_base (hp : p.Prime) (h2 : p ≠ 2) :
    ∃ z : ℕ, 1 < z ∧ z.Coprime p ∧ ∀ t : ℕ, z^t ≡ 1 [MOD p] ↔ (p-1) ∣ t := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,hb⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp,
    ← orderOf_injective (Units.coeHom _) Units.ext _] at hb
  let z := (b:ZMod p).val
  have hc : z.Coprime p := ZMod.val_coe_unit_coprime b
  have ht (t : ℕ) : z^t ≡ 1 [MOD p] ↔ (p-1) ∣ t := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,← hb,
      orderOf_dvd_iff_pow_eq_one,show (z:ZMod p) = b from ZMod.natCast_zmod_val _]
    rfl
  refine ⟨z,?_,hc,ht⟩
  have hp2 := hp.two_le
  by_contra hn
  rcases (show z = 0 ∨ z = 1 by omega) with h|h
  · exact hp.coprime_iff_not_dvd.mp hc.symm (by rw [h]; exact dvd_zero _)
  · have := Nat.le_of_dvd (by decide : 0 < 1) ((ht 1).mp (by rw [h,one_pow]))
    omega

structure Generator (p z : ℕ) : Prop where
  gt : 1 < z
  cop : z.Coprime p
  two : p = 2 → z = 5
  period : p ≠ 2 → ∀ t : ℕ, z^t ≡ 1 [MOD p] ↔ (p-1) ∣ t
  lift : p ≠ 2 → Principal p (z^(p-1)) 1

theorem subone_coprime (hp : p.Prime) : ¬ p ∣ p-1 := by
  have h := hp.two_le
  intro hd
  have := Nat.le_of_dvd (show 0 < p-1 by omega) hd
  omega

theorem generator_exists (hp : p.Prime) : ∃ z, Generator p z := by
  by_cases h2 : p = 2
  · subst p
    exact ⟨5,by decide,by decide,fun _ => rfl,fun h => False.elim (h rfl),fun h => False.elim (h rfl)⟩
  have hn := tsub_pos_iff_lt.mpr hp.one_lt
  obtain ⟨u,hu,hc,hb⟩ := field_base hp h2
  have mk (z : ℕ) (hz : 1 < z) (hc' : z.Coprime p) (he : z ≡ u [MOD p])
      (hl : ¬ z^(p-1) ≡ 1 [MOD p^2]) : Generator p z := by
    have hd := Nat.one_lt_pow hn.ne' hz
    refine ⟨hz,hc',fun h => False.elim (h2 h),fun _ t => ?_,fun _ =>
      ⟨by decide,fun h => False.elim (h2 h),hd,?_⟩⟩
    · rw [← hb]
      exact ⟨(he.pow t).symm.trans,(he.pow t).trans⟩
    · rw [order_eq hp (tsub_pos_of_lt hd),pow_one,← Nat.modEq_iff_dvd' hd.le,
        ← Nat.modEq_iff_dvd' hd.le]
      exact ⟨((he.pow _).trans ((hb _).mpr (dvd_refl _))).symm,fun h => hl h.symm⟩
  by_cases hh : u^(p-1) ≡ 1 [MOD p^2]
  · have hP := principal_one_add hp (show 0 < 1 by decide) (fun h => False.elim (h2 h))
    rw [pow_one] at hP
    have he : u*(1+p) ≡ u [MOD p] := by
      simpa only [mul_one] using (Nat.ModEq.refl u).mul (show 1+p ≡ 1 [MOD p] from Nat.add_modEq_right)
    refine ⟨u*(1+p),mk _ (by nlinarith) (hc.mul (hP.cop hp)) he ?_⟩
    rw [mul_pow]
    intro hs
    have H := (hh.mul (Nat.ModEq.refl ((1+p)^(p-1)))).symm.trans hs
    rw [one_mul,principal_cong_iff hP hp,show 2-1 = 1 by decide,pow_one] at H
    exact subone_coprime hp H
  exact ⟨u,mk u hu hc (Nat.ModEq.refl _) hh⟩

def eta (p t : ℕ) : ℕ :=
  if p = 2 then 2 + padicValNat 2 t else if p - 1 ∣ t then 1 + padicValNat p t else 0

theorem Generator.valuation (h : Generator p z) (hp : p.Prime) (ht : 0 < t) :
    padicValNat p (z^t-1) = eta p t := by
  unfold eta
  by_cases h2 : p = 2
  · subst p
    rw [h.two rfl,if_pos rfl]
    exact (principal_one_add Nat.prime_two (by decide : 0 < 2) (fun _ => le_rfl)).lte hp ht
  rw [if_neg h2]
  by_cases hd : p-1 ∣ t
  · rw [if_pos hd]
    obtain ⟨i,rfl⟩ := hd
    have hi : 0 < i := Nat.pos_of_mul_pos_left ht
    have hp1 := (tsub_pos_iff_lt.mpr hp.one_lt).ne'
    letI : Fact p.Prime := ⟨hp⟩
    rw [pow_mul,(h.lift h2).lte hp hi,padicValNat.mul hp1 hi.ne',
      padicValNat.eq_zero_of_not_dvd (subone_coprime hp),zero_add]
  rw [if_neg hd]
  apply padicValNat.eq_zero_of_not_dvd
  rw [← Nat.modEq_iff_dvd' (Nat.one_lt_pow ht.ne' h.gt).le,Nat.ModEq.comm,h.period h2]
  exact hd

end Detector
