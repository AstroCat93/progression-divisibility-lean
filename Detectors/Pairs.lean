import Detectors.Lists

/-!
# Correctness of the constrained and free pair lists
-/
namespace Detector
variable {A a C U p z f r h t d w o s x y : ℕ}

def FreePairs (s h p w : ℕ) :=
  ∀ x y : ℕ, x.Coprime p → y.Coprime p → P s h (x:ZMod (p^w)) y = 0

theorem FreePairs.pass (hp : p.Prime) (hz : z.Coprime p) (H : FreePairs s h p w) :
    Pass (freeList h p z) s (p^w) := by
  rw [pass_free]
  constructor
  · intro l _ i _
    simpa only [Nat.cast_pow] using H _ _ (hz.pow_left i) (hz.pow_left l)
  · intro _ l _ i _
    obtain ⟨y,he⟩ := neg_nat_rep hp (w+1) (z^l)
    have hy : y.Coprime p := by
      have hd := Nat.modEq_zero_iff_dvd.mp (he.of_dvd (dvd_pow (dvd_refl _) (Nat.succ_ne_zero _)))
      apply Nat.coprime_comm.mpr
      apply hp.coprime_iff_not_dvd.mpr
      intro hu
      exact hp.coprime_iff_not_dvd.mp (hz.pow_left l).symm ((Nat.dvd_add_right hu).mp hd)
    have he' : (y:ZMod (p^w)) = -(z:ZMod (p^w))^l := by
      rw [eq_neg_iff_add_eq_zero,← Nat.cast_pow,← Nat.cast_add,cast_zero_iff]
      exact Nat.modEq_zero_iff_dvd.mp (he.of_dvd (pow_dvd_pow _ (Nat.le_succ _)))
    simpa only [Nat.cast_pow,he'] using H _ _ (hz.pow_left i) hy

theorem pass_free_iff (hp : p.Prime) (hz : Generator p z) (hs : Odd s) :
    Pass (freeList h p z) s (p^w) ↔ FreePairs s h p w := by
  refine ⟨fun H => ?_,FreePairs.pass hp hz.cop⟩
  obtain ⟨h1,h2⟩ := pass_free.mp H
  let Z : ZMod (p^w) := z
  have hn (i l : ℕ) : P s h (Z^i) (Z^l) = 0 := by
    have hh : ∀ i < 4, ∀ l < 4, P s h (1*Z^i) (1*Z^l) = 0 := by
      intro i hi l hl
      rw [one_mul,one_mul]
      rcases le_total i l with h|h
      · exact h1 _ hl _ h
      · exact (P_symm _ _ _ _).trans (h1 _ hi _ h)
    simpa only [one_mul] using P_strip s h Z 1 1 hh i l
  have hneg {x y : ZMod (p^w)} (hxy : P s h y (-x) = 0) : P s h (-y) x = 0 := by
    simpa only [neg_neg,hxy,neg_zero] using P_neg hs h y (-x)
  have hf (hp2 : p = 2) (i l : ℕ) : P s h (Z^i) (-(Z^l)) = 0 := by
    have hh : ∀ i < 4, ∀ l < 4, P s h (1*Z^i) (-1*Z^l) = 0 := by
      intro i hi l hl
      rw [one_mul,neg_one_mul]
      rcases lt_trichotomy i l with he|he|he
      · exact h2 hp2 _ hl _ he
      · rw [he,P_opp hs]
      · rw [P_symm]
        exact hneg (h2 hp2 _ hi _ he)
    simpa only [one_mul,neg_one_mul] using P_strip s h Z 1 (-1) hh i l
  intro x y hx hy
  obtain ⟨i,hi⟩ := hz.orbit hp w hx
  obtain ⟨l,hl⟩ := hz.orbit hp w hy
  rcases hi with hi|⟨he,hi⟩ <;> rcases hl with hl|⟨he',hl⟩ <;> rw [hi,hl]
  · exact hn i l
  · exact hf he' i l
  · exact hneg (hf he i l)
  · rw [P_neg hs,hn i l,neg_zero]

theorem Part.dvd (H : Part p a f r) : p^f ∣ a := ⟨_,H.eq⟩

theorem Part.pos_dvd (H : Part p a f r) (hf : 0 < f) : p ∣ a :=
  (dvd_pow (dvd_refl p) hf.ne').trans H.dvd

theorem Part.zero (H : Part p a 0 r) (hp : p.Prime) : ¬ p ∣ a := by
  rw [H.eq,pow_zero,one_mul]
  exact hp.coprime_iff_not_dvd.mp H.unit.symm

theorem Tests.free (H : Tests s h a o C (p^w)) (hp : p.Prime)
    (ha : 0 < a) (hpa : ¬p ∣ a) (ho : o.Coprime a) (hc : C.Coprime a) :
    FreePairs s h p w :=
  fun _ _ hx hy => pair_of_K (hx.pow_right _)
    (H.K_free hp ha hpa ho hc (hx.mul hy) hx)

theorem Tests.free_two (H : Tests s h a 1 C (2^w))
    (ha : 0 < a) (hl : Part 2 a 1 r) (hc : C.Coprime a) : FreePairs s h 2 w := by
  intro x y hx hy
  have hc' := Nat.Coprime.of_dvd_right (hl.pos_dvd (by decide)) hc
  apply pair_of_K (hx.pow_right _)
  apply H.K_fixed Nat.prime_two ha hl hc (hx.mul hy) _ hx
  have hh := Nat.coprime_two_right.mp (hx.mul hy)
  have hh' := Nat.coprime_two_right.mp hc'
  rw [pow_one,Nat.ModEq,Nat.odd_iff.mp hh,Nat.odd_iff.mp hh']

theorem Tests.fixed (H : Tests s U a 1 C (p^w)) (hp : p.Prime)
    (ha : 0 < a) (hl : Part p a f r) (hc : C.Coprime a)
    (hf : 0 < f) (hz : z.Coprime p) :
    Pass (fixedList U z (C % p^f) (1+p^f)) s (p^w) := by
  rw [pass_fixed]
  intro i _ l _
  have hm : C % p^f ≡ C [MOD p^f] := Nat.mod_mod _ _
  have hg : (1+p^f)^l ≡ 1 [MOD p^f] := by
    simpa only [one_pow] using (Nat.add_modEq_right (a:=1) (n:=p^f)).pow l
  have he : C % p^f * (1+p^f)^l ≡ C [MOD p^f] := by simpa only [mul_one] using hm.mul hg
  have ht := (he.of_dvd (dvd_pow (dvd_refl _) hf.ne')).gcd_eq.trans
    (Nat.Coprime.of_dvd_right (hl.pos_dvd hf) hc)
  simpa only [Nat.cast_mul,Nat.cast_pow] using H.K_fixed hp ha hl hc ht he (hz.pow_left i)

theorem fixed_pair (hp : p.Prime) (hl : Part p a f r) (hc : C.Coprime a)
    (hf : 0 < f) (h2 : p = 2 → 2 ≤ f) (hz : Generator p z)
    (H : Pass (fixedList U z (C % p^f) (1+p^f)) s (p^w))
    (hx : x.Coprime p) (he : x*y ≡ C [MOD a]) : P s U (x:ZMod (p^w)) y = 0 := by
  have hm : C % p^f ≡ C [MOD p^f] := Nat.mod_mod _ _
  have hu := (hm.of_dvd (dvd_pow (dvd_refl _) hf.ne')).gcd_eq.trans
    (Nat.Coprime.of_dvd_right (hl.pos_dvd hf) hc)
  obtain ⟨l,hl'⟩ := (principal_one_add hp hf h2).translate hp w hu
    ((he.of_dvd hl.dvd).trans hm.symm)
  have HH := pass_fixed.mp H
  obtain ⟨i,hi⟩ := hz.orbit hp w hx
  have ht : K s U ((z:ZMod (p^w))^i) ((↑(C % p^f))*(↑(1+p^f:ℕ))^l) = 0 := by
    refine K_x (z := (z:ZMod (p^w))) ?_ i
    intro j hj
    exact K_t (HH j hj) l
  apply pair_of_K (hx.pow_right _)
  have hc' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hl'
  rw [Nat.cast_mul,Nat.cast_pow] at hc'
  rw [← hc']
  rcases hi with hi|⟨_,hi⟩
  · rw [hi]; exact ht
  · rw [hi,K_neg];exact ht

end Detector
