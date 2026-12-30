import Detectors.Recurrence

/-!
# Coefficientwise control at small prime powers
-/
namespace Detector
variable {s e n p Q m : ℕ} {c : ℤ}

theorem first32 (n : ℕ) : FirstRule n 32 5 := by
  intro x y _
  rw [show (x:ZMod 32)^5*(x^2-1 : ZMod 32)^2 = 0 from
    (show ∀ u : ZMod 32, u^5*(u^2-1)^2 = 0 by decide) x,zero_mul]

theorem first9 (n : ℕ) : FirstRule n 9 3 := by
  intro x y _
  rw [show (x:ZMod 9)^3*(x^2-1 : ZMod 9)^2 = 0 from
    (show ∀ u : ZMod 9, u^3*(u^2-1)^2 = 0 by decide) x,zero_mul]

theorem first512 (hn : n.Coprime 2) : FirstRule n 512 3 := by
  intro x y h
  obtain ⟨hx,hy⟩ := Nat.coprime_mul_iff_left.mp (h ▸ hn : (x*y).Coprime 2)
  obtain ⟨a,ha⟩ := odd_sq_cast (R:=ZMod 512) hx
  obtain ⟨b,hb⟩ := odd_sq_cast (R:=ZMod 512) hy
  rw [ha,hb,add_sub_cancel_left,add_sub_cancel_left]
  have h0 : (512:ZMod 512) = 0 := by decide
  linear_combination (x:ZMod 512)^3*a^2*b*h0

theorem second81 (hn : n.Coprime 3) : SecondRule n 81 (-2) := by
  intro x y h
  obtain ⟨hx,hy⟩ := Nat.coprime_mul_iff_left.mp (h ▸ hn : (x*y).Coprime 3)
  have sq3 (a : ℕ) (ha : a.Coprime 3) : (3:ZMod 81) ∣ (a:ZMod 81)^2-1 := by
    apply lift_factor (by decide : 3 ∣ 81)
    rw [map_sub,map_pow,map_natCast,map_one,sub_eq_zero]
    exact ZMod.pow_card_sub_one_eq_one ((ZMod.isUnit_iff_coprime _ _).mpr ha).ne_zero
  obtain ⟨a,ha⟩ := sq3 x hx
  obtain ⟨b,hb⟩ := sq3 y hy
  have hh : (x:ZMod 81)^4 + (↑(-2:ℤ):ZMod 81)*x^2 + 1 = ((x:ZMod 81)^2-1)^2 := by
    push_cast;ring
  rw [hh,ha,hb]
  have hz : (81:ZMod 81) = 0 := by decide
  linear_combination (x:ZMod 81)*a^3*b*hz

theorem second5 (n : ℕ) : SecondRule n 5 2 := by
  intro x y _
  exact (show ∀ x y : ZMod 5, x*(x^2-1)*(y^2-1)*(x^4+2*x^2+1) = 0 by decide) x y

theorem second7 (n : ℕ) : SecondRule n 7 1 := by
  intro x y _
  exact (show ∀ x y : ZMod 7, x*(x^2-1)*(y^2-1)*(x^4+1*x^2+1) = 0 by decide) x y

theorem second25 (hn : n%5 = 4) : SecondRule n 25 2 := by
  intro x y he
  have hz : 5 ∣ x*y+1 := by rw [he];omega
  have hh : (5:ZMod 25)*(x*y+1) = 0 := by
    rw [← Nat.cast_mul,← Nat.cast_one (R:=ZMod 25),← Nat.cast_add,
      show (5:ZMod 25) = ↑(5:ℕ) by rfl, ← Nat.cast_mul,cast_zero_iff]
    exact mul_dvd_mul (dvd_refl 5) hz
  exact (show ∀ x y : ZMod 25, 5*(x*y+1) = 0 →
    x*(x^2-1)*(y^2-1)*(x^4+2*x^2+1) = 0 by decide +kernel) x y hh

theorem SecondRule.coeff (hp : p.Prime) (h2 : p ≠ 2) (H : SecondRule n Q c)
    (hu : IsUnit (c:ZMod Q)) (hd : p^(cost p 1+e) ∣ Q)
    (h1 : p^e ∣ b 1 n) (h5 : p^e ∣ b 5 n) (hs : Odd s) : p^e ∣ b s n := by
  rw [b_pp hp odd_one] at h1
  rw [b_pp hp (by decide : Odd 5),cost_odd hp h2] at h5
  rw [b_pp hp hs,cost_odd hp h2]
  have h := hu.map (ZMod.castHom hd (ZMod (p^(cost p 1+e))))
  rw [map_intCast] at h
  exact (H.down hd).run h h1 h5 hs

theorem low_three (he : e ≤ 1 ∨ n.Coprime 3 ∧ e ≤ 3)
    (h1 : 3^e ∣ b 1 n) (h5 : 3^e ∣ b 5 n) (hs : Odd s) : 3^e ∣ b s n := by
  rcases he with h | ⟨hn,h⟩
  · by_cases h' : s = 1
    · rwa [h']
    rw [b_pp Nat.prime_three (by decide : Odd 5),cost_three] at h5
    rw [b_pp Nat.prime_three hs,cost_three]
    exact ((first9 n).down (pow_dvd_pow 3 (show 1+e ≤ 2 by omega))).from_five h5 hs
      (by obtain ⟨i,hi⟩ := hs;omega)
  · exact (second81 hn).coeff Nat.prime_three (by decide)
      (by exact (ZMod.isUnit_iff_coprime 79 81).mpr (by decide))
      (by rw [cost_three];exact pow_dvd_pow 3 (show 1+e ≤ 4 by omega)) h1 h5 hs

theorem low_five (he : e ≤ 1 ∨ n%5 = 4 ∧ e ≤ 2)
    (h1 : 5^e ∣ b 1 n) (h5 : 5^e ∣ b 5 n) (hs : Odd s) : 5^e ∣ b s n := by
  have hp : Nat.Prime 5 := by decide
  rcases he with h | ⟨hn,h⟩
  · exact (second5 n).coeff hp (by decide) ((ZMod.isUnit_iff_coprime 2 5).mpr (by decide))
      (by rw [cost_large hp le_rfl,zero_add];exact pow_dvd_pow 5 h) h1 h5 hs
  exact (second25 hn).coeff hp (by decide) ((ZMod.isUnit_iff_coprime 2 25).mpr (by decide))
    (by rw [cost_large hp le_rfl,zero_add];exact pow_dvd_pow 5 h) h1 h5 hs

theorem low_seven (he : e ≤ 1)
    (h1 : 7^e ∣ b 1 n) (h5 : 7^e ∣ b 5 n) (hs : Odd s) : 7^e ∣ b s n := by
  have hp : Nat.Prime 7 := by decide
  exact (second7 n).coeff hp (by decide) (by rw [Int.cast_one];exact isUnit_one)
    (by rw [cost_large hp (by decide),zero_add];exact pow_dvd_pow 7 he) h1 h5 hs

theorem low_odd_two (hn : n.Coprime 2) (he : e ≤ 6)
    (h1 : 2^e ∣ b 1 n) (h5 : 2^e ∣ b 5 n) (hs : Odd s) : 2^e ∣ b s n := by
  by_cases h' : s = 1
  · rwa [h']
  rw [b_pp Nat.prime_two (by decide : Odd 5),cost_two (by decide)] at h5
  rw [b_pp Nat.prime_two hs,cost_two h']
  exact ((first512 hn).down (pow_dvd_pow 2 (show 3+e ≤ 9 by omega))).from_five h5 hs
    (by obtain ⟨i,hi⟩ := hs;omega)

end Detector
