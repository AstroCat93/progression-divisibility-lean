import Detectors.CriticalStep
import Detectors.ZeroClass

/-!
# The exact obstruction to using weights 6 and 8

The shift remains an arbitrary integer. The criterion uses congruence modulo
512 rather than an equality with a particular representative.
-/
namespace Detector

variable {α A p f C v e X s : ℕ} {B : ℤ}

theorem pure_parts (hp : p.Prime) (hb : ¬((p^α:ℕ):ℤ) ∣ B) :
    ∃ v f C, α = v+f ∧ 0 < f ∧ C.Coprime p ∧
      ((p^v*C:ℕ):ℤ) ≡ B [ZMOD ((p^α:ℕ):ℤ)] := by
  obtain ⟨n,hn⟩ := exists_rep (pow_pos hp.pos α) B
  have hd : ¬p^α ∣ n := by
    intro h
    exact hb (Int.modEq_zero_iff_dvd.mp (hn.symm.trans
      (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr h))))
  obtain ⟨v,C,hc,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show n ≠ 0 from fun h => hd (h.symm ▸ dvd_zero _)) p hp.ne_one
  rw [he] at hd hn
  have hv : v < α := by
    by_contra h
    exact hd (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _)
  exact ⟨v,α-v,C,by omega,by omega,(hp.coprime_iff_not_dvd.mpr hc).symm,hn⟩

theorem pure_local (hp : p.Prime) (hf : 0 < f) (hc : C.Coprime p)
    (hb : ((p^v*C:ℕ):ℤ) ≡ B [ZMOD ((p^(v+f):ℕ):ℤ)]) (hs : Odd s) :
    p^e ∣ g s (p^(v+f)) B X ↔ Tests s (p^v) (p^f) 1 C (p^(cost p s + e)) := by
  rw [← g_congr hb]
  exact single_local (pure_reduction hp hf hc v) hp (dvd_pow (dvd_refl _) hf.ne') hs

theorem critical_orders (hf : 8 ≤ f) (hc : C ≡ 1 [MOD 256])
    (hb : ((2^1*C:ℕ):ℤ) ≡ B [ZMOD ((2^(1+f):ℕ):ℤ)]) (X : ℕ) :
    E 2 6 (2^(1+f)) B X = 6 ∧ E 2 8 (2^(1+f)) B X = 5 ∧
      E 2 10 (2^(1+f)) B X = 4 ∧ Estar 2 (2^(1+f)) B X = 4 := by
  have hu : C.Coprime 2 :=
    (hc.of_dvd (by decide : 2 ∣ 256)).gcd_eq.trans (Nat.coprime_one_left _)
  have h8 : (C:ZMod 8) = 1 := by
    rw [← Nat.cast_one (R := ZMod 8),ZMod.natCast_eq_natCast_iff]
    exact hc.of_dvd (by decide)
  have h7 : C ≡ 1 [MOD 2^7] := hc.of_dvd (by decide)
  have h (s e : ℕ) (hs : Odd s) (hs' : s%4 = 1 ∨ s = 3) :
      2^e ∣ g s (2^(1+f)) B X ↔ cost 2 s + e ≤ f ∧ C ≡ 1 [MOD 2^(cost 2 s + e)] ∧
      cost 2 s + e ≤ if s = 3 then 8 else 7 := by
    rw [pure_local Nat.prime_two (by omega) hu hb hs, pow_one]
    exact critical_step hs hs' (by omega) h8 hu
  have ha : 0 < 2^(1+f) := by positivity
  have h6 : E 2 6 (2^(1+f)) B X = 6 := by
    change padicValNat 2 (g 1 _ _ _) = _
    rw [order_g Nat.prime_two ha odd_one, h 1 6 odd_one (by decide),
      h 1 7 odd_one (by decide), cost_two_first]
    exact ⟨⟨by omega,h7,by decide⟩,fun hn => (by decide : ¬(1+7 ≤ 7)) hn.2.2⟩
  have he8 : E 2 8 (2^(1+f)) B X = 5 := by
    change padicValNat 2 (g 3 _ _ _) = _
    rw [order_g Nat.prime_two ha (by decide), h 3 5 (by decide) (by decide),
      h 3 6 (by decide) (by decide), cost_two (by decide)]
    exact ⟨⟨hf,hc,by decide⟩,fun hn => (by decide : ¬(3+6 ≤ 8)) hn.2.2⟩
  have h10 : E 2 10 (2^(1+f)) B X = 4 := by
    change padicValNat 2 (g 5 _ _ _) = _
    rw [order_g Nat.prime_two ha (by decide), h 5 4 (by decide) (by decide),
      h 5 5 (by decide) (by decide), cost_two (by decide)]
    exact ⟨⟨by omega,h7,by decide⟩,fun hn => (by decide : ¬(3+5 ≤ 7)) hn.2.2⟩
  exact ⟨h6,he8,h10,by rw [two_weights Nat.prime_two,h6,h10]; decide⟩

theorem at512 (X : ℕ) :
    E 2 6 512 2 X = 6 ∧ E 2 8 512 2 X = 5 ∧ E 2 10 512 2 X = 4 ∧ Estar 2 512 2 X = 4 :=
  critical_orders (f := 8) le_rfl (C := 1) (Nat.ModEq.refl _) (by decide) X

theorem at512_three (hs : s%4 = 3) (X : ℕ) : 2^5 ∣ g s 512 2 X := by
  have ho : Odd s := ⟨s/2,by omega⟩
  change 2^5 ∣ g s (2^(1+8)) 2 X
  rw [pure_local (B := 2) (v := 1) (f := 8) Nat.prime_two (by decide) (C := 1) (by decide)
    (by decide) ho, pow_one, cost_two (by omega)]
  exact critical_suffices ho (by decide) le_rfl (Nat.ModEq.refl _) (.inr ⟨hs,le_rfl⟩)

theorem six_eight_obstruction (hp : p.Prime) (α : ℕ) (B : ℤ) (X : ℕ) :
    Estar p (p^α) B X ≠ min (E p 6 (p^α) B X) (E p 8 (p^α) B X) ↔
      p = 2 ∧ 9 ≤ α ∧ B ≡ 2 [ZMOD 512] := by
  constructor
  · intro hne
    have hA := pow_pos hp.pos α
    have hs3 : Odd 3 := by decide
    let e := min (padicValNat p (g 1 (p^α) B X)) (padicValNat p (g 3 (p^α) B X))
    have hlt : Estar p (p^α) B X < e := lt_of_le_of_ne
      (le_min (joint_le_weight hp hA odd_one) (joint_le_weight hp hA hs3)) hne
    have h1 : p^e ∣ g 1 (p^α) B X := (order_ge hp (g_pos hA odd_one B X)).mp (min_le_left _ _)
    have h3 : p^e ∣ g 3 (p^α) B X := (order_ge hp (g_pos hA hs3 B X)).mp (min_le_right _ _)
    have he : 0 < e := lt_of_le_of_lt (Nat.zero_le _) hlt
    have hb : ¬((p^α:ℕ):ℤ) ∣ B := by
      intro hb
      have h := g_zero_class hA hb odd_one X
      unfold e at hlt
      rw [h,padicValNat.one] at hlt
      omega
    obtain ⟨v,f,C,rfl,hf,hc,hb'⟩ := pure_parts hp hb
    rw [pure_local hp hf hc hb' odd_one] at h1
    rw [pure_local hp hf hc hb' hs3] at h3
    have bad : ¬ (p = 2 → 3%4 = 1 ∨ v ≠ 1 ∨ e ≤ 4) := by
      intro h4
      have hd : p^e ∣ joint (p^(v+f)) B X := by
        apply (dvd_joint_iff hA).mpr
        intro s hs
        rw [pure_local hp hf hc hb' hs]
        exact test_transfer hp (pow_pos hp.pos _) he (by decide) hs3 h4 hs h1 h3
      exact (not_le_of_gt hlt) ((order_ge hp (joint_pos hA B X)).mpr hd)
    have hp2 : p = 2 := by by_contra h; exact bad (fun h' => (h h').elim)
    have hv : v = 1 := by by_contra h; exact bad (fun _ => .inr (.inl h))
    have h5 : 5 ≤ e := by by_contra h; exact bad (fun _ => .inr (.inr (by omega)))
    subst p v
    rw [pow_one, cost_two (by decide : 3 ≠ 1)] at h3
    obtain ⟨hw,hc'⟩ := critical_forced le_rfl hs3 (by omega) hf hc h3
    have h8 := hc'.of_dvd (pow_dvd_pow 2 (show 8 ≤ 3+e by omega))
    have hz : ((2^1*C:ℕ):ℤ) ≡ ((2^1*1:ℕ):ℤ) [ZMOD ((2^1*2^8:ℕ):ℤ)] :=
      Int.natCast_modEq_iff.mpr (h8.mul_left' _)
    have h9 : 9 ≤ 1+f := by omega
    exact ⟨rfl,h9,(hb'.symm.of_dvd (Int.natCast_dvd_natCast.mpr (pow_dvd_pow 2 h9))).trans hz⟩
  · rintro ⟨rfl,h9,hb⟩
    obtain ⟨n,hn⟩ := exists_rep (pow_pos (by decide : 0 < 2) α) B
    have he : n ≡ 2*1 [MOD 2*256] := Int.natCast_modEq_iff.mp
      ((hn.of_dvd (Int.natCast_dvd_natCast.mpr (pow_dvd_pow 2 h9))).trans hb)
    obtain ⟨C,rfl⟩ := (he.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
    have hc := Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0) he
    obtain ⟨f,hf⟩ := Nat.exists_eq_add_of_le (show 1 ≤ α by omega)
    subst α
    obtain ⟨h6,h8,_,hs⟩ := critical_orders (by omega : 8 ≤ f) hc hn X
    rw [h6,h8,hs]
    decide

end Detector
