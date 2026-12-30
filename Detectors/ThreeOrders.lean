import Detectors.SharpWeights

/-!
# The exceptional first-weight rule at three and witnesses for sharpness
-/
namespace Detector
variable {p v f C t X w s : ℕ} {B : ℤ}

theorem pure_rows (hp : p.Prime) (h2 : p ≠ 2) (hf : 0 < f) (hc : C.Coprime p) :
    Tests s (p^v) (p^f) 1 C (p^w) ↔
    ∀ t, t ≡ C [MOD p^f] → Row s (p^v) p w t := by
  constructor
  · intro h t ht
    have hta : t.Coprime (p^f) := ht.gcd_eq.trans (hc.pow_right _)
    have htp := (Nat.coprime_pow_right_iff hf _ _).mp hta
    exact h.row hp (pow_pos hp.pos _) hta htp (by simpa using ht)
  · intro h
    apply Tests.of_odd (hp.odd_of_ne_two h2).pow
    intro x y hx _ he
    rw [one_mul] at he
    obtain ⟨hx1,hx2⟩ := Nat.coprime_mul_iff_right.mp hx
    exact pair_of_K hx2 (h _ he x ((Nat.coprime_pow_right_iff hf _ _).mp hx1))

theorem three_first_exact (hv : 0 < v) (hf : 0 < f) (hc : C.Coprime 3)
    (hb : ((3^v*C:ℕ):ℤ) ≡ B [ZMOD ((3^(v+f):ℕ):ℤ)]) (X : ℕ) :
    E 3 6 (3^(v+f)) B X =
      if 2 ≤ f ∧ ((v = 1 ∧ (C:ZMod 9) = 1) ∨ (2 ≤ v ∧ (C:ZMod 9) = 4)) then 1 else 0 := by
  have h (e : ℕ) : 3^e ∣ g 1 (3^(v+f)) B X ↔
      ∀ t, t ≡ C [MOD 3^f] → Row 1 (3^v) 3 (1+e) t := by
    rw [pure_local Nat.prime_three hf hc hb odd_one,cost_three,
      pure_rows Nat.prime_three (by decide) hf hc]
  have h1 : 3^1 ∣ g 1 (3^(v+f)) B X ↔
      2 ≤ f ∧ ((v = 1 ∧ (C:ZMod 9) = 1) ∨ (2 ≤ v ∧ (C:ZMod 9) = 4)) := by
    rw [h]
    constructor
    · intro H
      have h0 := (first_three_at_nine hv hc).mp (H C (Nat.ModEq.refl _))
      have ht : C+3^f ≡ C [MOD 3^f] := by simp [Nat.ModEq,Nat.add_mod]
      have ht' : (C+3^f).Coprime 3 :=
        (ht.of_dvd (dvd_pow (dvd_refl 3) hf.ne')).gcd_eq.trans hc
      have h2 := (first_three_at_nine hv ht').mp (H _ ht)
      have h9 : C+3^f ≡ C [MOD 3^2] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2
        · exact h2.2.trans h0.2.symm
        · omega
        · omega
        · exact h2.2.trans h0.2.symm
      exact ⟨two_powers_gap Nat.prime_three (Nat.ModEq.refl _) h9,h0⟩
    · rintro ⟨hf',h0⟩ t ht
      have ht' : t.Coprime 3 :=
        (ht.of_dvd (dvd_pow (dvd_refl 3) hf.ne')).gcd_eq.trans hc
      rw [first_three_at_nine hv ht',(ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (ht.of_dvd (pow_dvd_pow 3 hf'))]
      exact h0
  change padicValNat 3 (g 1 _ _ _) = _
  have ha : 0 < 3^(v+f) := by positivity
  split
  · rename_i he
    exact (order_g Nat.prime_three ha odd_one).mpr
      ⟨h1.mpr he,fun hd => first_three_bound hv hc ((h 2).mp hd _ (Nat.ModEq.refl _))⟩
  · rename_i he
    exact (order_g Nat.prime_three ha odd_one).mpr ⟨one_dvd _, fun hd => he (h1.mp hd)⟩

theorem high81 (hs : 3 ≤ s) (ho : Odd s) (X : ℕ) :
    3 ∣ g s 81 9 X ∧ ¬3 ∣ g s 81 36 X := by
  have h (C : ℕ) (hc : C.Coprime 3) :
      3 ∣ g s 81 ((3^2*C:ℕ):ℤ) X ↔
      ∀ t, t ≡ C [MOD 9] → Row s (3^2) 3 2 t := by
    change 3^1 ∣ g s (3^(2+2)) _ _ ↔ _
    rw [pure_local (v := 2) (f := 2) Nat.prime_three (by decide) hc (Int.ModEq.refl _) ho,
      cost_three,pure_rows Nat.prime_three (by decide) (by decide) hc]
    rfl
  constructor
  · apply (h 1 (by decide)).mpr
    intro t ht
    exact three_high_at_one (by decide) hs
      (((ZMod.natCast_eq_natCast_iff _ _ _).mpr ht).trans Nat.cast_one)
  · intro hd
    exact three_at_four (by decide : 0 < 2) hs (by decide : (↑(4:ℕ):ZMod 9) = 4)
      ((h 4 (by decide)).mp hd 4 (Nat.ModEq.refl _))

theorem first81 (X : ℕ) :
    E 3 6 81 9 X = 0 ∧ E 3 6 81 36 X = 1 ∧ Estar 3 81 9 X = 0 := by
  have h1 : E 3 6 81 9 X = 0 :=
    (three_first_exact (v := 2) (f := 2) (C := 1) (by decide) (by decide)
      (by decide) (B := 9) (by decide) X).trans (by decide)
  have h2 : E 3 6 81 36 X = 1 :=
    (three_first_exact (v := 2) (f := 2) (C := 4) (by decide) (by decide)
      (by decide) (B := 36) (by decide) X).trans (by decide)
  exact ⟨h1,h2,joint_of_weight Nat.prime_three (by decide) odd_one (one_dvd _) h1⟩

/-- Agreement of all divisibility thresholds is meaningful even for the
empty set of test weights. -/
def Recovers (S : Set ℕ) : Prop :=
  ∀ (p α : ℕ), p.Prime → 0 < α → ∀ (B : ℤ) (X e : ℕ),
    (∀ k ∈ S, p^e ∣ G k (p^α) B X) ↔ p^e ∣ joint (p^α) B X

theorem sharp_weight_set (S : Set ℕ) (valid : ∀ k ∈ S, 6 ≤ k ∧ Even k) :
    Recovers S ↔ 6 ∈ S ∧ ∃ i : ℕ, 10+4*i ∈ S := by
  constructor
  · intro H
    constructor
    · by_contra h
      have hd : 3^1 ∣ joint 81 9 1 := by
        apply (H 3 4 Nat.prime_three (by decide) 9 1 1).mp
        intro k hk
        obtain ⟨h6,he⟩ := valid _ hk
        have h8 : 8 ≤ k := by
          have hne : k ≠ 6 := fun h' => h (h' ▸ hk)
          obtain ⟨m,hm⟩ := he
          omega
        exact (high81 (by omega : 3 ≤ k-5) (weight_odd he h6) 1).1
      exact ((order_joint Nat.prime_three (by decide)).mp (first81 1).2.2).2 hd
    · by_contra h
      have hd : 2^5 ∣ joint 512 2 1 := by
        apply (H 2 9 Nat.prime_two (by decide) 2 1 5).mp
        intro k hk
        obtain ⟨h6,he⟩ := valid _ hk
        by_cases h1 : k = 6
        · subst k
          have h6' : padicValNat 2 (g 1 512 2 1) = 6 := (at512 1).1
          exact (order_ge Nat.prime_two (g_pos (by decide : 0 < 512) odd_one 2 1)).mp
            (by omega)
        have h3 : (k-5)%4 = 3 := by
          by_contra h'
          obtain ⟨m,hm⟩ := he
          have hk' : 10+4*((k-10)/4) = k := by omega
          exact h ⟨(k-10)/4,hk'.symm ▸ hk⟩
        exact at512_three h3 1
      exact ((order_joint Nat.prime_two (by decide)).mp (at512 1).2.2.2).2 hd
  · rintro ⟨h6, i,hi⟩ p α hp _ B X e
    have hA := pow_pos hp.pos α
    constructor
    · intro h
      have h1 : e ≤ E p 6 (p^α) B X :=
        (order_ge (e := e) hp (g_pos hA odd_one B X)).mpr (h 6 h6)
      have h2 : e ≤ E p (10+4*i) (p^α) B X := by
        obtain ⟨hk,he⟩ := valid _ hi
        exact (order_ge (e := e) hp (g_pos hA (weight_odd he hk) B X)).mpr (h (10+4*i) hi)
      apply (order_ge hp (joint_pos hA B X)).mp
      change e ≤ Estar p (p^α) B X
      rw [two_weights_family hp α B X i]
      exact le_min h1 h2
    · intro hd k hk
      obtain ⟨h6',he⟩ := valid _ hk
      exact hd.trans (joint_dvd_g hA (weight_odd he h6'))

end Detector
