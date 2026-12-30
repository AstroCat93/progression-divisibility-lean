import Detectors.NonunitTwo

/-!
# Explicit simultaneous order in the nonunit dyadic case
-/
namespace Detector
variable {s v f C X t : ℕ} {B : ℤ}

theorem critical_exact (hf : 3 ≤ f) (hc : C.Coprime 2) (hc' : C%8 = 1)
    (hb : ((2^1*C:ℕ):ℤ) ≡ B [ZMOD ((2^(1+f):ℕ):ℤ)])
    (ho : Odd s) (hs : s%4 = 1 ∨ s = 3) (X : ℕ) :
    padicValNat 2 (g s (2^(1+f)) B X) =
      min (clip 2 f ((C:ℤ)-1)) (if s = 3 then 8 else 7) - cost 2 s := by
  have h8 : (C:ZMod 8) = 1 := (ZMod.natCast_eq_natCast_iff C 1 8).mpr hc'
  apply pure_order_of_tests Nat.prime_two (by omega) hc hb ho
  intro w
  rw [pow_one, critical_step ho hs hf h8 hc,le_min_iff,clip_one,and_assoc]

theorem critical_triple (hf : 3 ≤ f) (hc : C.Coprime 2) (hc' : C%8 = 1)
    (hb : ((2^1*C:ℕ):ℤ) ≡ B [ZMOD ((2^(1+f):ℕ):ℤ)]) (X : ℕ) :
    let a := clip 2 f ((C:ℤ)-1)
    E 2 6 (2^(1+f)) B X = min a 7 - 1 ∧ E 2 8 (2^(1+f)) B X = min a 8 - 3 ∧
    E 2 10 (2^(1+f)) B X = min a 7 - 3 ∧ Estar 2 (2^(1+f)) B X = min 4 (a-3) := by
  have h1 := critical_exact hf hc hc' hb odd_one (by decide) X
  have h3 := critical_exact hf hc hc' hb (by decide : Odd 3) (by decide) X
  have h5 := critical_exact hf hc hc' hb (by decide : Odd 5) (by decide) X
  rw [cost_two_first,if_neg (by decide)] at h1
  rw [cost_two (by decide),if_pos rfl] at h3
  rw [cost_two (by decide),if_neg (by decide)] at h5
  refine ⟨h1,h3,h5,?_⟩
  rw [two_weights Nat.prime_two]
  change min (padicValNat 2 (g 1 _ _ _)) (padicValNat 2 (g 5 _ _ _)) = _
  rw [h1,h5];omega

theorem minus_raw_low (hf : 3 ≤ f) (hc : C.Coprime 2) (hc' : C%8 = 7) :
    Tests 1 (2^v) (2^f) 1 C 4 := by
  have h9 : ¬ C ≡ 1 [MOD 8] := by unfold Nat.ModEq;omega
  change Tests 1 (2^v) (2^f) 1 C (2^2)
  rw [tests_rows_diag Nat.prime_two (by omega) hc]
  refine ⟨?_,no_diag hf h9⟩
  intro t ht x hx
  have h4 : t ≡ 3 [MOD 4] :=
    (ht.of_dvd (pow_dvd_pow 2 (show 2 ≤ f by omega))).trans (by unfold Nat.ModEq;omega)
  have h3 : (t:ZMod 4) = 3 := (ZMod.natCast_eq_natCast_iff _ 3 _).mpr h4
  have hx' := pow_unit hx 2
  rw [show (2^2:ℕ).totient = 2 by decide] at hx'
  rw [K_first,h3]
  exact (show ∀ x a b c : ZMod 4, x^2 = 1 →
    a*((1+b^2*3^2)*(x^4+x^2*3)-b*(x^2*3^2+x^4*3))-c*(x^6+3^3)=0 by
      decide) _ _ _ _ hx'

theorem minus_raw_high (hv : 0 < v) (hf : 3 ≤ f) (hc' : C%8 = 7) :
    Tests 5 (2^v) (2^f) 1 C 16 := by
  constructor
  · intro x y hx hy he
    rw [one_mul] at he
    have hu (x : ℕ) (h : x.Coprime (2^f*16)) : x.Coprime 2 :=
      h.of_dvd_right (dvd_mul_of_dvd_right (by decide : 2 ∣ 16) _)
    rw [pair16 hv (by decide) (hu _ hx) (hu _ hy), ← Nat.cast_mul,sub_eq_zero]
    have h8 : x*y%8 = 7 := (show x*y%8 = C%8 from he.of_dvd (pow_dvd_pow 2 hf)).trans hc'
    have hh : x*y ≡ 7 [MOD 16] ∨ x*y ≡ 15 [MOD 16] := by unfold Nat.ModEq;omega
    rcases hh with hh|hh <;> rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hh] <;> decide
  · intro z hz he
    have hz' := hz.of_dvd_right (dvd_mul_of_dvd_right (by decide : 2 ∣ 16) _)
    rw [one_mul] at he
    exact no_diag hf (show ¬C ≡ 1 [MOD 8] by unfold Nat.ModEq;omega)
      (s:=5) (v:=v) (w:=4) z hz' he

theorem minus_exact (hv : 0 < v) (hf : 3 ≤ f) (hc : C.Coprime 2) (hc' : C%8 = 7)
    (hb : ((2^v*C:ℕ):ℤ) ≡ B [ZMOD ((2^(v+f):ℕ):ℤ)]) (X : ℕ) :
    Estar 2 (2^(v+f)) B X = 1 := by
  have hh : 0 < f := by omega
  have ha : 0 < 2^(v+f) := by positivity
  rw [two_weights Nat.prime_two]
  have h1 : 1 ≤ E 2 6 (2^(v+f)) B X := by
    change 1 ≤ padicValNat 2 (g 1 _ _ _)
    rw [order_ge Nat.prime_two (g_pos ha odd_one _ _),pure_local Nat.prime_two hh hc hb odd_one,
      cost_two_first]
    exact minus_raw_low hf hc hc'
  have h5 : E 2 10 (2^(v+f)) B X = 1 := by
    have hs : Odd 5 := by decide
    change padicValNat 2 (g 5 _ _ _) = _
    rw [order_g Nat.prime_two ha hs,pure_local Nat.prime_two hh hc hb hs,
      pure_local Nat.prime_two hh hc hb hs,cost_two (by decide)]
    refine ⟨minus_raw_high hv hf hc',fun h => ?_⟩
    have h8 : (C:ZMod 8) = 7 := (ZMod.natCast_eq_natCast_iff _ 7 8).mpr hc'
    exact minus_bound hv (by decide) hs hc h8
      (((tests_rows_diag Nat.prime_two hh hc).mp h).1 C (Nat.ModEq.refl _))
  rw [h5,min_eq_right h1]

theorem dyadic_outside (hv : 0 < v) (hf : 0 < f) (hc : C.Coprime 2)
    (hb : ((2^v*C:ℕ):ℤ) ≡ B [ZMOD ((2^(v+f):ℕ):ℤ)])
    (hn : ¬ (3 ≤ f ∧ (C%8 = 1 ∨ C%8 = 7))) (X : ℕ) :
    E 2 10 (2^(v+f)) B X = 0 := by
  have hs : Odd 5 := by decide
  change padicValNat 2 (g 5 _ _ _) = _
  rw [order_g Nat.prime_two (by positivity) hs,pow_zero,pure_local Nat.prime_two hf hc hb hs,
    cost_two (by decide),tests_rows_diag Nat.prime_two hf hc]
  refine ⟨one_dvd _,fun H => ?_⟩
  have h (t : ℕ) (ht : t ≡ C [MOD 2^f]) : t%8 = 1 ∨ t%8 = 7 := by
    have h' := pair16_sign hv (by decide : 3 ≤ 5) (class_unit hf hc ht) (H.1 t ht)
    rw [← Nat.cast_one (R:=ZMod 8),show (7:ZMod 8) = ↑(7:ℕ) by rfl,
      ZMod.natCast_eq_natCast_iff,ZMod.natCast_eq_natCast_iff] at h'
    exact h'
  have hl : f < 3 := by
    by_contra! hf'
    exact hn ⟨hf',h C (Nat.ModEq.refl _)⟩
  have ho := Nat.odd_iff.mp (Nat.coprime_two_right.mp hc)
  have h4 : 3 ≡ C [MOD 4] ∨ 5 ≡ C [MOD 4] := by unfold Nat.ModEq;omega
  rcases h4 with h4|h4
  · exact (by decide : ¬(3%8 = 1 ∨ 3%8 = 7)) (h 3 (h4.of_dvd (pow_dvd_pow 2 (show f ≤ 2 by omega))))
  exact (by decide : ¬(5%8 = 1 ∨ 5%8 = 7)) (h 5 (h4.of_dvd (pow_dvd_pow 2 (show f ≤ 2 by omega))))

theorem joint_two_table (hv : 0 < v) (hf : 0 < f) (hc : C.Coprime 2)
    (hb : ((2^v*C:ℕ):ℤ) ≡ B [ZMOD ((2^(v+f):ℕ):ℤ)]) (X : ℕ) :
    Estar 2 (2^(v+f)) B X =
      if 3 ≤ f ∧ C%8 = 7 then 1
      else if v = 1 ∧ 3 ≤ f ∧ C%8 = 1 then min 4 (clip 2 f ((C:ℤ)-1) - 3) else 0 := by
  split
  · rename_i h
    exact minus_exact hv h.1 hc h.2 hb X
  rename_i hn
  split
  · rename_i h
    obtain ⟨rfl,hf',hc'⟩ := h
    exact (critical_triple hf' hc hc' hb X).2.2.2
  rename_i hn'
  rw [two_weights Nat.prime_two]
  by_cases h : 3 ≤ f ∧ C%8 = 1
  · have hv' : 2 ≤ v := by omega
    have h1 : E 2 6 (2^(v+f)) B X = 0 := by
      change padicValNat 2 (g 1 _ _ _) = _
      rw [order_g Nat.prime_two (by positivity) odd_one,pow_zero,
        pure_local Nat.prime_two hf hc hb odd_one,cost_two_first,tests_rows_diag Nat.prime_two hf hc]
      have h8 : (C:ZMod 8) = 1 := (ZMod.natCast_eq_natCast_iff _ 1 8).mpr h.2
      obtain ⟨z,hz,he⟩ := square_of_one_mod8 h8 f
      exact ⟨one_dvd _,fun H => first_no_diag hv' hz (H.2 z hz he)⟩
    rw [h1,zero_min]
  rw [dyadic_outside hv hf hc hb (by omega) X,min_zero]

end Detector
