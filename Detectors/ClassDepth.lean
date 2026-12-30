import Detectors.Force

/-!
# The minimum over the full product class
-/
namespace Detector
variable {p s v w f C X m : ℕ} {B : ℤ}

theorem clip_one : w ≤ clip p f ((C:ℤ)-1) ↔ w ≤ f ∧ C ≡ 1 [MOD p^w] := by
  rw [clip_iff,depth_cast,Int.cast_sub,Int.cast_natCast,Int.cast_one,sub_eq_zero,
    ← ZMod.natCast_eq_natCast_iff,Nat.cast_one]

theorem row_cong {t u h : ℕ} (ht : t ≡ u [MOD p^w]) :
    Row s h p w t ↔ Row s h p w u := by
  unfold Row
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr ht]

theorem rows_class_lift (hp : p.Prime) (h2 : p ≠ 2) (hv : 0 < v)
    (hs : 3 ≤ s) (ho : Odd s) (hf : 0 < f)
    (hc : C ≡ 1 [MOD p]) (hd : p-1 ∣ 2*(s+1)) :
    (∀ t, t ≡ C [MOD p^f] → Row s (p^v) p w t) ↔
      w ≤ min (clip p f ((C:ℤ)-1)) (liftLambda p (s+1) (2*v)) := by
  have hl := liftLambda_lt hp h2 hv hs ho
  rw [le_min_iff,clip_one]
  constructor
  · intro H
    have h0 := H C (Nat.ModEq.refl _)
    have hw : w ≤ s := by
      by_contra! h
      have h' := h0.down h.le
      have h1 := force_one hp h2 hv hs le_rfl hc h'
      exact (not_le.mpr hl) ((row_lift hp h2 hv hs ho hd le_rfl).mp ((row_cong h1).mp h'))
    have h1 := force_one hp h2 hv hs hw hc h0
    have h' : C+p^f ≡ C [MOD p^f] := by simp [Nat.ModEq,Nat.add_mod]
    have h2' := force_one hp h2 hv hs hw
      ((h'.of_dvd (dvd_pow (dvd_refl _) hf.ne')).trans hc) (H _ h')
    exact ⟨⟨two_powers_gap hp h1 h2',h1⟩,(row_lift hp h2 hv hs ho hd hw).mp ((row_cong h1).mp h0)⟩
  · rintro ⟨⟨hw,hc'⟩,he⟩ t ht
    rw [row_cong ((ht.of_dvd (pow_dvd_pow p hw)).trans hc')]
    exact (row_lift hp h2 hv hs ho hd (by omega)).mpr he

theorem prime_large_or_three (hp : p.Prime) (h2 : p ≠ 2) : p = 3 ∨ 5 ≤ p := by
  have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  have := hp.two_le
  omega

theorem odd_obstruction (hp : p.Prime) (h2 : p ≠ 2) (hv : 0 < v)
    (hs : 3 ≤ s) (ho : Odd s) (hf : 0 < f) (hc : C.Coprime p)
    (hb : ((p^v*C:ℕ):ℤ) ≡ B [ZMOD ((p^(v+f):ℕ):ℤ)])
    (hn : ¬(C ≡ 1 [MOD p] ∧ p-1 ∣ 2*(s+1))) (X : ℕ) :
    padicValNat p (g s (p^(v+f)) B X) = 0 := by
  rw [order_g hp (pow_pos hp.pos _) ho,pow_zero,
    pure_local hp hf hc hb ho,pure_rows hp h2 hf hc]
  refine ⟨one_dvd _,fun H => hn ?_⟩
  have h := H C (Nat.ModEq.refl _)
  rcases prime_large_or_three hp h2 with rfl | hl
  · rw [cost_three] at h
    have h9 := force_three hv hs ho hc h
    have h9' : C ≡ 1 [MOD 9] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h9)
    exact ⟨h9'.of_dvd (by decide),dvd_mul_right _ _⟩
  · exact force_large hp hl hv hs ho hc (h.down (by omega))

theorem first_exact_large (hp : p.Prime) (hl : 5 ≤ p) (hv : 0 < v)
    (hf : 0 < f) (hc : C.Coprime p)
    (hb : ((p^v*C:ℕ):ℤ) ≡ B [ZMOD ((p^(v+f):ℕ):ℤ)]) (X : ℕ) :
    padicValNat p (g 1 (p^(v+f)) B X) = if p = 5 ∧ C ≡ 1 [MOD p] then 1 else 0 := by
  have H (i : ℕ) : p^i ∣ g 1 (p^(v+f)) B X ↔ ∀ t, t ≡ C [MOD p^f] → Row 1 (p^v) p i t := by
    rw [pure_local hp hf hc hb odd_one,cost_large hp hl,zero_add,pure_rows hp (by omega) hf hc]
  rw [order_g hp (pow_pos hp.pos _) odd_one]
  split
  · rename_i h
    rcases h with ⟨rfl,hc'⟩
    rw [H,H]
    refine ⟨fun t ht => at_five hv odd_one ?_,fun h => lift_five hv (h C (Nat.ModEq.refl _))⟩
    have he := (ht.of_dvd (dvd_pow (dvd_refl _) hf.ne')).trans hc'
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  rename_i h
  rw [pow_zero,H]
  refine ⟨one_dvd _,fun he => h ?_⟩
  obtain ⟨hp',hc'⟩ := first_large hp hl hv hc (he C (Nat.ModEq.refl _))
  exact ⟨hp',(ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hc')⟩

/-- The exceptional first weight at 3, then the general odd-prime formula. -/
def oddOrder (p s v f C : ℕ) : ℕ :=
  if p = 3 ∧ s = 1 then
    if 2 ≤ f ∧ ((v = 1 ∧ (C:ZMod 9) = 1) ∨ (2 ≤ v ∧ (C:ZMod 9) = 4)) then 1 else 0
  else if C ≡ 1 [MOD p] ∧ p-1 ∣ 2*(s+1) then
    min (clip p f ((C:ℤ)-1)) (liftLambda p (s+1) (2*v)) - (if p = 3 then 1 else 0)
  else 0

theorem nonunit_odd (hp : p.Prime) (h2 : p ≠ 2) (hv : 0 < v)
    (hf : 0 < f) (hc : C.Coprime p)
    (hb : ((p^v*C:ℕ):ℤ) ≡ B [ZMOD ((p^(v+f):ℕ):ℤ)]) (ho : Odd s) (X : ℕ) :
    padicValNat p (g s (p^(v+f)) B X) = oddOrder p s v f C := by
  unfold oddOrder
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact three_first_exact hv hf hc hb X
  rename_i hn
  by_cases hs : s = 1
  · subst s
    have hl := (prime_large_or_three hp h2).resolve_left fun h => hn ⟨h,rfl⟩
    rw [first_exact_large hp hl hv hf hc hb X]
    have hd : p-1 ∣ 2*(1+1) ↔ p = 5 := by
      refine ⟨fun h => ?_,fun h => by rw [h]⟩
      have := Nat.le_of_dvd (by decide : 0 < 2*(1+1)) h
      omega
    split
    · rename_i h
      rw [if_pos (And.intro h.2 (hd.mpr h.1))]
      obtain ⟨rfl,h⟩ := h
      have hh : 1 ≤ clip 5 f ((C:ℤ)-1) := clip_one.mpr ⟨hf,by rwa [pow_one]⟩
      rw [liftLambda,liftSize,padicValNat.eq_zero_of_not_dvd (by decide : ¬5 ∣ 1+1)]
      split_ifs <;> omega
    rename_i h
    rw [if_neg (fun H => h ⟨hd.mp H.2,H.1⟩)]
  have hs' : 3 ≤ s := by obtain ⟨i,hi⟩ := ho;omega
  split
  · rename_i h
    rw [pure_order_of_rows hp h2 hf hc hb ho (fun _ => rows_class_lift hp h2 hv hs' ho hf h.1 h.2) X]
    rcases prime_large_or_three hp h2 with rfl | h
    · rw [cost_three,if_pos rfl]
    rw [cost_large hp h,if_neg (by omega)]
  · rename_i h
    exact odd_obstruction hp h2 hv hs' ho hf hc hb h X

end Detector
