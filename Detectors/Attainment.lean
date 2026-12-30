import Detectors.Bounds

/-!
# Sharp unit-class witnesses

Use small residue tables only for the divisibility of individual factors.
All lifts are covered by divisibility in the larger residue ring.
-/
namespace Detector

variable {m Q a C r p X w e : ℕ}

theorem lift_factor (hd : m ∣ Q) [NeZero Q] (z : ZMod Q)
    (hz : ZMod.castHom hd (ZMod m) z = 0) : (m:ZMod Q) ∣ z := by
  have h : m ∣ z.val := by
    rw [← cast_zero_iff]
    have h' := congrArg (ZMod.castHom hd (ZMod m)) (ZMod.natCast_zmod_val z)
    rw [map_natCast,hz] at h'
    exact h'
  obtain ⟨b,hb⟩ := h
  exact ⟨b,by rw [← Nat.cast_mul,← hb,ZMod.natCast_zmod_val]⟩

theorem zero_three_factors {u v w : ℕ} {x y z : ZMod Q}
    (hd : Q ∣ u*v*w) (h1 : (u:ZMod Q) ∣ x) (h2 : (v:ZMod Q) ∣ y)
    (h3 : (w:ZMod Q) ∣ z) : x*y*z = 0 := by
  have h := mul_dvd_mul (mul_dvd_mul h1 h2) h3
  rw [← Nat.cast_mul, ← Nat.cast_mul, (cast_zero_iff _ _).mpr hd] at h
  exact zero_dvd_iff.mp h

theorem pair_sharp_two (x y : ℕ) (ht : x*y ≡ 7 [MOD 16]) :
    P 1 1 (x:ZMod 1024) y = 0 := by
  let π := ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8)
  have table : ∀ a b : ZMod 16, a*b = 7 →
      (π (a+b) = 0 ∧ a^2-1 = 0 ∧ b^2-1 = 0) ∨
      (a+b = 0 ∧ π (a^2-1) = 0 ∧ π (b^2-1) = 0) := by unfold π; decide
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  have h := table _ _ he
  simp only [π,map_natCast,map_sub,map_add,map_pow,map_one] at h
  rw [P_one,pow_one,pow_one]
  rcases h with ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩
  · apply zero_three_factors (by decide : 1024 ∣ 8*16*16)
    · apply lift_factor (by decide : 8 ∣ 1024); simpa only [map_natCast,map_sub,map_add,map_pow,map_one] using hx
    · apply lift_factor (by decide : 16 ∣ 1024); simpa only [map_natCast,map_sub,map_add,map_pow,map_one] using hy
    · apply lift_factor (by decide : 16 ∣ 1024); simpa only [map_natCast,map_sub,map_add,map_pow,map_one] using hz
  · apply zero_three_factors (by decide : 1024 ∣ 16*8*8)
    · apply lift_factor (by decide : 16 ∣ 1024); simpa only [map_natCast,map_sub,map_add,map_pow,map_one] using hx
    · apply lift_factor (by decide : 8 ∣ 1024); simpa only [map_natCast,map_sub,map_add,map_pow,map_one] using hy
    · apply lift_factor (by decide : 8 ∣ 1024); simpa only [map_natCast,map_sub,map_add,map_pow,map_one] using hz

theorem pair_sharp_three (x y : ℕ) (ht : x*y ≡ 2 [MOD 9]) :
    P 1 1 (x:ZMod 81) y = 0 := by
  let π := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
  have table : ∀ a b : ZMod 9, a*b = 2 →
      π (a+b) = 0 ∧ π (a^2-1) = 0 ∧ π (b^2-1) = 0 ∧
        (a+b = 0 ∨ a^2-1 = 0 ∨ b^2-1 = 0) := by unfold π; decide
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  have h := table _ _ he
  simp only [π,map_natCast,map_sub,map_add,map_pow,map_one] at h
  rw [P_one,pow_one,pow_one]
  obtain ⟨hx,hy,hz,h⟩ := h
  have hx3 := lift_factor (by decide : 3 ∣ 81) ((x:ZMod 81)+y) (by simpa only [map_natCast,map_sub,map_add,map_pow,map_one] using hx)
  have hy3 := lift_factor (by decide : 3 ∣ 81) ((x:ZMod 81)^2-1) (by simpa only [map_natCast,map_sub,map_add,map_pow,map_one] using hy)
  have hz3 := lift_factor (by decide : 3 ∣ 81) ((y:ZMod 81)^2-1) (by simpa only [map_natCast,map_sub,map_add,map_pow,map_one] using hz)
  rcases h with h | h | h
  · exact zero_three_factors (by decide : 81 ∣ 9*3*3) (lift_factor (by decide) _ (by simpa only [map_natCast,map_sub,map_add,map_pow,map_one] using h)) hy3 hz3
  · exact zero_three_factors (by decide : 81 ∣ 3*9*3) hx3 (lift_factor (by decide) _ (by simpa only [map_natCast,map_sub,map_add,map_pow,map_one] using h)) hz3
  · exact zero_three_factors (by decide : 81 ∣ 3*3*9) hx3 hy3 (lift_factor (by decide) _ (by simpa only [map_natCast,map_sub,map_add,map_pow,map_one] using h))

theorem pair_sharp_five (x y : ℕ) (h : x*y ≡ 2 [MOD 5]) : P 1 1 (x:ZMod 5) y = 0 := by
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  exact (show ∀ u v : ZMod 5, u*v = 2 → P 1 1 u v = 0 by decide) _ _ he

theorem pair_sharp_seven (x y : ℕ) (h : x*y ≡ 3 [MOD 7]) : P 1 1 (x:ZMod 7) y = 0 := by
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  exact (show ∀ u v : ZMod 7, u*v = 3 → P 1 1 u v = 0 by decide) _ _ he

theorem cop_reduced (ha : 0 < a) (hc : C.Coprime a) : Reduced a C 1 a 1 C :=
  ⟨zero_lt_one,ha,zero_lt_one,by simp,by rw [one_mul],
    fun _ hp hd => (hp.not_dvd_one hd).elim,hc,one_dvd _⟩

theorem sharp_raw (hd : m ∣ a) (hr : C ≡ r [MOD m])
    (hP : ∀ x y : ℕ, x*y ≡ r [MOD m] → P 1 1 (x:ZMod Q) y = 0)
    (hD : ∀ z : ZMod m, z*z ≠ r) : Tests 1 1 a 1 C Q := by
  constructor
  · intro x y _ _ he
    rw [one_mul] at he
    exact hP _ _ ((he.of_dvd hd).trans hr)
  · intro z _ he
    rw [one_mul] at he
    exfalso
    apply hD z
    rw [← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
    exact (he.of_dvd hd).trans hr

theorem sharp_lower (hp : p.Prime) (ha : 0 < a) (hc : C.Coprime a) (hd : p ∣ a)
    (H : Tests 1 1 a 1 C (p^w)) (hw : cost p 1 + e ≤ w)
    {e' : ℕ} (hw' : cost p 5 + e' ≤ w) (X : ℕ) :
    p^e ∣ g 1 a C X ∧ p^e' ∣ joint a C X := by
  have h := cop_reduced ha hc
  refine ⟨(single_local h hp hd odd_one).mpr (H.down hw),?_⟩
  apply (dvd_joint_iff ha).mpr
  intro s hs
  rw [single_local h hp hd hs]
  apply (H.of_first hs).down
  by_cases h2 : p = 2
  · subst p
    rw [cost_two (by decide : 5 ≠ 1)] at hw'
    by_cases h1 : s = 1
    · rw [h1,cost_two_first];omega
    · rw [cost_two h1];omega
  rw [cost_odd hp h2 s]
  rwa [cost_odd hp h2 5] at hw'

theorem sharp5040 (X : ℕ) :
    G 6 5040 4007 X = 483840 ∧ joint 5040 4007 X = 120960 := by
  have ha : 0 < 5040 := by decide
  have hc : Nat.Coprime 4007 5040 := by decide
  have H2 : Tests 1 1 5040 1 4007 (2^10) :=
    sharp_raw (by decide : 16 ∣ 5040) (by decide : 4007 ≡ 7 [MOD 16])
      pair_sharp_two (by decide)
  have H3 : Tests 1 1 5040 1 4007 (3^4) :=
    sharp_raw (by decide : 9 ∣ 5040) (by decide : 4007 ≡ 2 [MOD 9])
      pair_sharp_three (by decide)
  have H5 : Tests 1 1 5040 1 4007 (5^1) :=
    sharp_raw (by decide : 5 ∣ 5040) (by decide : 4007 ≡ 2 [MOD 5])
      pair_sharp_five (by decide)
  have H7 : Tests 1 1 5040 1 4007 (7^1) :=
    sharp_raw (by decide : 7 ∣ 5040) (by decide : 4007 ≡ 3 [MOD 7])
      pair_sharp_seven (by decide)
  obtain ⟨h2,h2'⟩ := sharp_lower (e := 9) (e' := 7) Nat.prime_two ha hc (by decide) H2
    (by rw [cost_two_first]) (by rw [cost_two (by decide)]) X
  obtain ⟨h3,h3'⟩ := sharp_lower (e := 3) (e' := 3) Nat.prime_three ha hc (by decide) H3
    (by rw [cost_three]) (by rw [cost_three]) X
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  obtain ⟨h5,h5'⟩ := sharp_lower (e := 1) (e' := 1) hp5 ha hc (by decide) H5
    (by rw [cost_large hp5 (by decide)]) (by rw [cost_large hp5 (by decide)]) X
  obtain ⟨h7,h7'⟩ := sharp_lower (e := 1) (e' := 1) hp7 ha hc (by decide) H7
    (by rw [cost_large hp7 (by decide)]) (by rw [cost_large hp7 (by decide)]) X
  have ⟨hu,hv⟩ := reduced_cap (cop_reduced ha hc) X
  have h35 : Nat.Coprime (3^3) (5^1*7^1) := by decide
  have h57 : Nat.Coprime (5^1) (7^1) := by decide
  exact ⟨Nat.dvd_antisymm hu
    ((show Nat.Coprime (2^9) (3^3*(5^1*7^1)) by decide).mul_dvd_of_dvd_of_dvd h2
      (h35.mul_dvd_of_dvd_of_dvd h3 (h57.mul_dvd_of_dvd_of_dvd h5 h7))),
    Nat.dvd_antisymm hv
    ((show Nat.Coprime (2^7) (3^3*(5^1*7^1)) by decide).mul_dvd_of_dvd_of_dvd h2'
      (h35.mul_dvd_of_dvd_of_dvd h3' (h57.mul_dvd_of_dvd_of_dvd h5' h7')))⟩

theorem maximum_reduced {A : ℕ} {B : ℤ} (ha : 0 < A) (hb : B.natAbs.Coprime A) (X : ℕ) :
    G 6 A B X ∣ 483840 ∧ joint A B X ∣ 120960 := by
  obtain ⟨n,hn⟩ := exists_rep ha B
  have hc : n.Coprime A := by
    apply Nat.coprime_of_dvd
    intro p hp hpn hpa
    have hd := (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hpn))
    have hpb := Int.modEq_zero_iff_dvd.mp
      ((hn.symm.of_dvd (Int.natCast_dvd_natCast.mpr hpa)).trans hd)
    exact hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (Int.natCast_dvd.mp hpb) hb) hpa
  rw [G,← g_congr hn,← joint_congr hn]
  exact reduced_cap (cop_reduced ha hc) X

end Detector
