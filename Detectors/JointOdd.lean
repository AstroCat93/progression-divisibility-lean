import Detectors.JointDyadic

/-!
# Explicit simultaneous order for pure odd steps and unit classes
-/
namespace Detector
variable {p s v f C X : ℕ} {B : ℤ}

theorem joint_three_table (hv : 0 < v) (hf : 0 < f) (hc : C.Coprime 3)
    (hb : ((3^v*C:ℕ):ℤ) ≡ B [ZMOD ((3^(v+f):ℕ):ℤ)]) (X : ℕ) :
    Estar 3 (3^(v+f)) B X =
      if v = 1 ∧ 2 ≤ f ∧ (C:ZMod 9) = 1 then 1 else 0 := by
  have hs : Odd 5 := by decide
  have ha : 0 < 3^(v+f) := by positivity
  have eq : 1 ≤ E 3 10 (3^(v+f)) B X ↔
      ∀ t, t ≡ C [MOD 3^f] → Row 5 (3^v) 3 2 t := by
    change 1 ≤ padicValNat 3 (g 5 _ _ _) ↔ _
    rw [order_ge Nat.prime_three (g_pos ha hs _ _),pure_local Nat.prime_three hf hc hb hs,
      cost_three,pure_rows Nat.prime_three (by decide) hf hc]
  rw [two_weights Nat.prime_three,three_first_exact hv hf hc hb X]
  split
  · rename_i h
    rcases h with ⟨h,⟨hv',hh⟩|⟨hv',hh⟩⟩
    · rw [if_pos ⟨hv',h,hh⟩,min_eq_left (eq.mpr ?_)]
      intro t ht
      exact three_high_at_one hv (by decide)
        (((ZMod.natCast_eq_natCast_iff _ _ _).mpr (ht.of_dvd (pow_dvd_pow _ h))).trans hh)
    · have hz : ¬1 ≤ E 3 10 (3^(v+f)) B X :=
        fun he => three_at_four hv (by decide) hh (eq.mp he C (Nat.ModEq.refl _))
      rw [if_neg (by omega)]
      omega
  · rw [if_neg (by tauto),zero_min]

theorem joint_large_table (hp : p.Prime) (hl : 5 ≤ p) (hv : 0 < v) (hf : 0 < f)
    (hc : C.Coprime p) (hb : ((p^v*C:ℕ):ℤ) ≡ B [ZMOD ((p^(v+f):ℕ):ℤ)]) (X : ℕ) :
    Estar p (p^(v+f)) B X = if p = 5 ∧ C ≡ 1 [MOD p] then 1 else 0 := by
  rw [two_weights hp]
  change min (padicValNat p (g 1 _ _ _)) _ = _
  rw [first_exact_large hp hl hv hf hc hb]
  split
  · rename_i h
    obtain ⟨rfl,hc'⟩ := h
    apply min_eq_left
    change 1 ≤ padicValNat 5 (g 5 _ _ _)
    have hs : Odd 5 := by decide
    rw [order_ge hp (g_pos (by positivity) hs _ _),pure_local hp hf hc hb hs,
      cost_large hp hl,zero_add,pure_rows hp (by decide) hf hc]
    intro t ht
    apply at_five hv hs
    have he := (ht.of_dvd (dvd_pow (dvd_refl _) hf.ne')).trans hc'
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  exact zero_min _

theorem joint_unit_table (hp : p.Prime) (hf : 0 < f) (hc : C.Coprime p)
    (hb : (C:ℤ) ≡ B [ZMOD ((p^f:ℕ):ℤ)]) (X : ℕ) :
    Estar p (p^f) B X = unitOrder p (if p = 2 then 5 else 1) f C := by
  rw [two_weights hp]
  change min (padicValNat p (g 1 _ _ _)) (padicValNat p (g 5 _ _ _)) = _
  by_cases h : p = 2
  · subst p
    rw [unit_formula hp hf hc hb odd_one,unit_formula hp hf hc hb (by decide : Odd 5),if_pos rfl]
    unfold unitOrder
    simp only [if_pos rfl,if_true,cost_two_first,cost_two (by decide : 5 ≠ 1)]
    omega
  rw [if_neg h, ← unit_formula hp hf hc hb odd_one, min_eq_left]
  have ha := pow_pos hp.pos f
  have hh : ((p^0*C:ℕ):ℤ) ≡ B [ZMOD ((p^(0+f):ℕ):ℤ)] := by simpa using hb
  let e := padicValNat p (g 1 (p^f) B X)
  have H : p^e ∣ g 1 (p^(0+f)) B X := by rw [zero_add];exact pow_padicValNat_dvd
  rw [pure_local hp hf hc hh odd_one,pow_zero] at H
  have hd : p^e ∣ g 5 (p^(0+f)) B X := by
    rw [pure_local hp hf hc hh (by decide : Odd 5),pow_zero,cost_odd hp h]
    exact H.of_first (by decide)
  rw [zero_add] at hd
  exact (order_ge hp (g_pos ha (by decide : Odd 5) _ _)).mpr hd

end Detector
