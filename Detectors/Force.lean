import Detectors.Lambda

/-!
# What the product must satisfy at an odd prime
-/
namespace Detector
variable {p s g w t x z : ℕ}

theorem product_square (hp : p.Prime) (hg : 0 < g) (hs : 3 ≤ s) (hw : w ≤ s)
    (ht : t.Coprime p) (H : Row s (p^g) p w t) : (t:ZMod (p^w))^2 = 1 := by
  have h := H 1 (Nat.coprime_one_left _)
  rw [Nat.cast_one,K_high hp hg hs hw] at h
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (ht.pow_right w)
  have hh : Depth p w ((1-((p:ℤ)^g)^2)*((t:ℤ)^2-1)) := by
    rw [depth_cast]
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_pow,Int.cast_natCast]
    apply (hu.pow s).mul_right_inj.mp
    rw [mul_zero]
    linear_combination -h
  have hp0 := tight_cop hp (Nat.coprime_one_left p)
  rw [Nat.cast_one] at hp0
  have h1 := hp0.sub (depth_down (tight_power hp (g*2)).lo (by omega))
  rw [pow_mul] at h1
  rw [depth_cancel hp _ h1,depth_cast,Int.cast_sub,Int.cast_pow,Int.cast_one,Int.cast_natCast,
    sub_eq_zero] at hh
  exact hh

theorem force_one (hp : p.Prime) (h2 : p ≠ 2) (hg : 0 < g) (hs : 3 ≤ s) (hw : w ≤ s)
    (ht : t ≡ 1 [MOD p]) (H : Row s (p^g) p w t) : t ≡ 1 [MOD p^w] := by
  have ht' : t.Coprime p := ht.gcd_eq.trans (Nat.gcd_one_left _)
  have h := product_square hp hg hs hw ht' H
  have hu : (t+1).Coprime p := (ht.add_right 1).gcd_eq.trans
    (small_unit hp (by decide : 0 < 1+1) (by have := hp.two_le;omega))
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
  have hh := (ZMod.isUnit_iff_coprime _ _).mpr (hu.pow_right w)
  rw [Nat.cast_add,Nat.cast_one] at hh
  apply hh.mul_right_inj.mp
  linear_combination h

theorem force_three (hg : 0 < g) (hs : 3 ≤ s) (ho : Odd s) (ht : t.Coprime 3)
    (H : Row s (3^g) 3 2 t) : (t:ZMod 9) = 1 := by
  have h := product_square Nat.prime_three hg hs (by omega) ht H
  rcases (show ∀ x : ZMod 9, x^2 = 1 → x = 1 ∨ x = -1 by decide) _ h with h1|h1
  · exact h1
  have h2 := H 2 (by decide)
  rw [K_high Nat.prime_three hg hs (by omega),Nat.cast_ofNat,Nat.cast_ofNat,
    three_sq hg,h1,ho.neg_one_pow,(ho.add_even (show Even 2 by decide)).neg_one_pow] at h2
  have h3 : ((2:ZMod 9)^2-1)*(((2:ZMod 9)^2)^(s+1)+1) = 0 := by
    rw [← pow_mul]
    linear_combination -h2
  obtain ⟨a,ha⟩ := sub_one_dvd_pow_sub_one ((2:ZMod 9)^2) (s+1)
  have h4 : ((2:ZMod 9)^2-1)^2 = 0 := by decide
  have h6 : (6:ZMod 9) = 0 := by
    linear_combination h3 - (2^2-1)*ha - a*h4
  exact ((by decide : (6:ZMod 9) ≠ 0) h6).elim

theorem square_sign (hp : p.Prime) (hg : 0 < g) (hs : 3 ≤ s) (ho : Odd s) (ht : t.Coprime p)
    (H : Row s (p^g) p 1 t) (hx : x.Coprime p) (hne : (x:ZMod p)^2 ≠ 1) :
    ((x:ZMod p)^2)^(s+1) = t := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := H x hx
  have hq := product_square hp hg hs (by omega) ht H
  rw [K_high hp hg hs (by omega),pow_zero_mod (by omega),pow_one p] at h
  rw [pow_one p] at hq
  have ht' : (t:ZMod p)^s = t := by
    obtain ⟨k,hk⟩ := ho
    rw [hk,pow_succ,pow_mul,hq,one_pow,one_mul]
  rw [pow_add (t:ZMod p),ht',hq] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination -h

theorem force_large (hp : p.Prime) (hl : 5 ≤ p) (hg : 0 < g) (hs : 3 ≤ s)
    (ho : Odd s) (ht : t.Coprime p) (H : Row s (p^g) p 1 t) :
    t ≡ 1 [MOD p] ∧ p-1 ∣ 2*(s+1) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := generator_exists hp
  have hn : (z:ZMod p)^2 ≠ 1 := by
    rw [ne_eq,← Nat.cast_pow,← Nat.cast_one (R := ZMod p),
      ZMod.natCast_eq_natCast_iff,hz.period (by omega)]
    exact fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd;omega
  have he := square_sign hp hg hs ho ht H hz.cop hn
  have h1 : (t:ZMod p) = 1 := by
    by_cases h : ((z:ZMod p)^2)^2 = 1
    · obtain ⟨k,hk⟩ := ho.add_one.two_dvd
      rw [← he,hk,pow_mul,h,one_pow]
    have h' := square_sign hp hg hs ho ht H (hz.cop.pow_left 2) (by rw [Nat.cast_pow];exact h)
    rw [Nat.cast_pow,← pow_mul,mul_comm 2 (s+1),pow_mul,he] at h'
    have hq := product_square hp hg hs (by omega) ht H
    rw [pow_one p] at hq
    exact h'.symm.trans hq
  rw [← Nat.cast_one (R:=ZMod p),ZMod.natCast_eq_natCast_iff] at h1
  rw [← pow_mul,← Nat.cast_pow,ZMod.natCast_eq_natCast_iff] at he
  exact ⟨h1,(hz.period (by omega) _).mp (he.trans h1)⟩

end Detector
