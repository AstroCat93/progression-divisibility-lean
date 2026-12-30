import Detectors.SmallUnit

/-!
# Unit classes at the small odd primes
-/
namespace Detector
variable {s p x t C f b X : ℕ} {B : ℤ}

theorem class_unit (hf : 0 < f) (hc : C.Coprime p) (he : t ≡ C [MOD p^f]) : t.Coprime p :=
  (he.of_dvd (dvd_pow (dvd_refl _) hf.ne')).gcd_eq.trans hc

theorem pure_unit_rows (hp : p.Prime) (h2 : p ≠ 2) (hf : 0 < f) (hc : C.Coprime p)
    (hb : (C:ℤ) ≡ B [ZMOD ((p^f:ℕ):ℤ)]) (hs : Odd s)
    (lo : ∀ t, t ≡ C [MOD p^f] → Row s 1 p b t)
    (hi : ∃ t, t ≡ C [MOD p^f] ∧ ¬Row s 1 p (b+1) t) (X : ℕ) :
    padicValNat p (g s (p^f) B X) = b - cost p s := by
  have hb' : ((p^0*C:ℕ):ℤ) ≡ B [ZMOD ((p^(0+f):ℕ):ℤ)] := by simpa using hb
  have hh (w : ℕ) : (∀ t, t ≡ C [MOD p^f] → Row s (p^0) p w t) ↔ w ≤ b := by
    rw [pow_zero]
    obtain ⟨t,ht,hn⟩ := hi
    exact ⟨fun h => le_of_not_gt fun hgt => hn ((h _ ht).down hgt),
      fun h u hu => (lo _ hu).down h⟩
  simpa only [zero_add] using pure_order_of_rows hp h2 hf hc hb' hs hh X

theorem uniform_unit_row (hp : p.Prime) (h2 : p ≠ 2) (hf : 0 < f) (hc : C.Coprime p)
    (hb : (C:ℤ) ≡ B [ZMOD ((p^f:ℕ):ℤ)]) (hs : Odd s)
    (h : ∀ t, t ≡ C [MOD p^f] → BestRow s 1 p t b) (X : ℕ) :
    padicValNat p (g s (p^f) B X) = b - cost p s := by
  exact pure_unit_rows hp h2 hf hc hb hs (fun t ht => (h _ ht b).mpr le_rfl)
    ⟨C,Nat.ModEq.refl _,fun hw => by have := (h _ (Nat.ModEq.refl _) _).mp hw;omega⟩ X

theorem unit_seven (hf : 0 < f) (hc : C.Coprime 7)
    (hb : (C:ℤ) ≡ B [ZMOD ((7^f:ℕ):ℤ)]) (hs : Odd s) (hn : ¬3 ∣ s) (X : ℕ) :
    padicValNat 7 (g s (7^f) B X) = if C%7=3 ∨ C%7=5 then 1 else 0 := by
  have hp : Nat.Prime 7 := by decide
  have H (t : ℕ) (ht : t ≡ C [MOD 7^f]) : BestRow s 1 7 t (rowSeven C) := by
    have he : t%7 = C%7 := ht.of_dvd (dvd_pow (dvd_refl 7) hf.ne')
    rw [show rowSeven C = rowSeven t by unfold rowSeven;rw [he]]
    exact row_seven hs (class_unit hf hc ht) hn
  rw [uniform_unit_row hp (by decide) hf hc hb hs H,cost_large hp (by decide),Nat.sub_zero]
  rfl

theorem unit_five (hf : 0 < f) (hc : C.Coprime 5)
    (hb : (C:ℤ) ≡ B [ZMOD ((5^f:ℕ):ℤ)]) (hs : Odd s) (X : ℕ) :
    padicValNat 5 (g s (5^f) B X) =
      (if C%5=4 then 0 else 1) + if C%5 = 1 ∧ 5 ∣ s then 1 else 0 := by
  have hp : Nat.Prime 5 := by decide
  have H (t : ℕ) (ht : t ≡ C [MOD 5^f]) : BestRow s 1 5 t (fiveTotal s C) := by
    have he : t%5 = C%5 := ht.of_dvd (dvd_pow (dvd_refl 5) hf.ne')
    rw [show fiveTotal s C = fiveTotal s t by unfold fiveTotal rowFive;rw [he]]
    exact row_five hs (class_unit hf hc ht)
  rw [uniform_unit_row hp (by decide) hf hc hb hs H,cost_large hp (by decide),Nat.sub_zero]
  rfl

def threeClass (s f C : ℕ) :=
  if C%3 = 1 then 1 else 2 + padicValNat 3 s + if 2 ≤ f ∧ C%9 ≠ 8 then 1 else 0

theorem unit_three (hf : 0 < f) (hc : C.Coprime 3)
    (hb : (C:ℤ) ≡ B [ZMOD ((3^f:ℕ):ℤ)]) (hs : Odd s) (X : ℕ) :
    padicValNat 3 (g s (3^f) B X) = threeClass s f C := by
  have hp := Nat.prime_three
  have h3 : C%3 ≠ 0 := mt Nat.dvd_of_mod_eq_zero (hp.coprime_iff_not_dvd.mp hc.symm)
  have hl (t : ℕ) (ht : t ≡ C [MOD 3^f]) : threeClass s f C + 1 ≤ threeTotal s t := by
    have he : t%3 = C%3 := ht.of_dvd (dvd_pow (dvd_refl 3) hf.ne')
    have h9 (h : 2 ≤ f) : t%9 = C%9 := ht.of_dvd (pow_dvd_pow 3 h)
    unfold threeClass threeTotal rowThree
    rw [he]
    by_cases h : 2 ≤ f
    · rw [h9 h];split_ifs <;> omega
    split_ifs <;> omega
  have hu : ∃ t, t ≡ C [MOD 3^f] ∧ threeClass s f C + 1 = threeTotal s t := by
    by_cases h : f = 1 ∧ C%3 = 2
    · refine ⟨8,by rw [h.1,pow_one,Nat.ModEq,h.2],?_⟩
      simp [threeClass,threeTotal,rowThree,h.1,h.2]
      omega
    refine ⟨C,Nat.ModEq.refl _,?_⟩
    unfold threeClass threeTotal rowThree
    split_ifs <;> omega
  obtain ⟨t,ht,he⟩ := hu
  have H := pure_unit_rows (b:=threeClass s f C + 1) hp (by decide) hf hc hb hs
    (fun t ht => (row_three hs (class_unit hf hc ht) _).mpr (hl t ht))
    ⟨t,ht,fun hw => by have := (row_three hs (class_unit hf hc ht) _).mp hw;omega⟩ X
  rwa [cost_three,Nat.add_sub_cancel] at H

end Detector
