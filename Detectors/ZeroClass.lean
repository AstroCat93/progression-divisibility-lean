import Detectors.TwoWeights

/-!
# The zero residue class
-/
namespace Detector

variable {s A X p g : ℕ} {B : ℤ}

theorem no_free_prime (hp : p.Prime) (hg : 2 ≤ g) (hs : Odd s)
    (H : Tests s (p^g) 1 (p^g) 0 (p^(cost p s + 1))) : False := by
  have aux (t : ℕ) (ht : t.Coprime p) : Row s (p^g) p (cost p s + 1) t :=
    H.row hp zero_lt_one (Nat.coprime_one_right _) ht Nat.modEq_one
  have h3 : s ≠ 1 → 3 ≤ s := by obtain ⟨k,hk⟩ := hs; omega
  by_cases h2 : p = 2
  · subst p
    by_cases h1 : s = 1
    · subst s
      rw [cost_two_first] at H
      exact first_no_diag hg (Nat.coprime_one_left _) (H.2 1 (by decide) Nat.modEq_one)
    · have he := aux 3 (by decide)
      rw [cost_two h1] at he
      have ht := pair16_sign (by omega : 0 < g) (h3 h1) (by decide : Nat.Coprime 3 2) he
      exact (by decide : ¬((↑(3:ℕ):ZMod 8) = 1 ∨ (↑(3:ℕ):ZMod 8) = 7)) ht
  by_cases hp3 : p = 3
  · subst p
    rw [cost_three] at aux
    by_cases h1 : s = 1
    · subst s
      have ht := (first_three_at_nine (by omega : 0 < g) (Nat.coprime_one_left _)).mp
        (aux 1 (by decide))
      rcases ht with h | h
      · omega
      · exact (by decide : (↑(1:ℕ):ZMod 9) ≠ 4) h.2
    · exact three_at_four (by omega) (h3 h1)
        (by decide : (↑(4:ℕ):ZMod 9) = 4) (aux 4 (by decide))
  have h5 : 5 ≤ p := by
    have h := hp.two_le
    have h4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
    omega
  have htp : Nat.Coprime 2 p := small_unit hp (by decide) (by omega)
  have ht := aux 2 htp
  rw [cost_large hp h5,zero_add] at ht
  by_cases h1 : s = 1
  · subst s
    obtain ⟨rfl,h⟩ := first_large hp h5 (by omega) htp ht
    exact (by decide : (↑(2:ℕ):ZMod 5) ≠ 1) h
  · have h := ht 1 (Nat.coprime_one_left _)
    rw [K_high hp (by omega) (h3 h1) (by omega),pow_one p,Nat.cast_one,
      ZMod.natCast_self,zero_pow (by omega : g ≠ 0)] at h
    have hu := ((ZMod.isUnit_iff_coprime _ _).mpr htp).pow s
    have hz : (↑(3:ℕ) : ZMod p) = 0 := by
      apply hu.mul_right_inj.mp
      rw [mul_zero]
      push_cast at h ⊢
      linear_combination -h
    have := Nat.le_of_dvd (by decide : 0 < 3) ((cast_zero_iff _ _).mp hz)
    omega

theorem zero_reduced (hA : 0 < A) (hb : (A:ℤ) ∣ B) : Reduced A B 1 1 A 0 := by
  refine ⟨zero_lt_one,zero_lt_one,hA,by simp,?_,fun _ hp hd => (hp.not_dvd_one hd).elim,
    Nat.coprime_one_right _,dvd_zero _⟩
  simpa only [mul_zero, Nat.cast_zero] using (Int.modEq_zero_iff_dvd.mpr hb).symm

/-- Corollary 1 for any integer shift divisible by the step. -/
theorem g_zero_class (hA : 0 < A) (hb : (A:ℤ) ∣ B) (hs : Odd s) (X : ℕ) :
    Detector.g s A B X = 1 := by
  by_contra he
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
  obtain ⟨d,R,hl⟩ := exists_part hp hA
  rw [← pow_one p,g_local (zero_reduced hA hb) hp hl hs] at hd
  have h := hd (d+2) ⟨by omega,fun h => (hp.not_dvd_one h).elim⟩
  rw [one_mul] at h
  exact no_free_prime hp (by omega) hs h

theorem joint_zero_class (hA : 0 < A) (hb : (A:ℤ) ∣ B) (X : ℕ) : joint A B X = 1 := by
  have h := joint_dvd_g (B := B) (X := X) hA odd_one
  rw [g_zero_class hA hb odd_one] at h
  exact Nat.eq_one_of_dvd_one h

end Detector
