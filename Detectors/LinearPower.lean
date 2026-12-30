import Detectors.BigTie

/-!
# Stable lifts for the two small odd ties
-/
namespace Detector
variable {r : ℕ} {x a n : ℤ}

theorem linear_power (ha : x ≡ 1+a [ZMOD n]) (hn : n ∣ a^2) (i : ℕ) :
    x^i ≡ 1+a*i [ZMOD n] := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,Nat.cast_succ]
    apply (ih.mul ha).trans
    rw [Int.modEq_iff_dvd,show 1+a*((i:ℤ)+1) - (1+a*i)*(1+a) = a^2*(-i) by ring]
    exact dvd_mul_of_dvd_left hn _

theorem cube_step {D X : ℤ} (hd : 9 ∣ D) (hx : X ≡ 1+D*3*16 [ZMOD D*81]) :
    X^3 ≡ 1+D*3*3*16 [ZMOD D*3*81] := by
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp hx.symm
  obtain ⟨d,rfl⟩ := hd
  let b := 16+27*a
  have he : X = 1+9*d*3*b := by unfold b;linear_combination ha
  have hb : b = 16+27*a := rfl
  apply Int.ModEq.symm
  rw [he,Int.modEq_iff_dvd]
  refine ⟨a+d*b^2+9*d^2*b^3,?_⟩
  linear_combination 81*d*hb

theorem quintic_step {D X : ℤ} (hd : 25 ∣ D) (hx : X ≡ 1+D*5*18 [ZMOD D*125]) :
    X^5 ≡ 1+D*5*5*18 [ZMOD D*5*125] := by
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp hx.symm
  obtain ⟨d,rfl⟩ := hd
  let b := 18+25*a
  have he : X = 1+25*d*5*b := by unfold b;linear_combination ha
  have hb : b = 18+25*a := rfl
  apply Int.ModEq.symm
  rw [he,Int.modEq_iff_dvd]
  refine ⟨a+10*d*b^2+1250*d^2*b^3+78125*d^3*b^4+1953125*d^4*b^5,?_⟩
  linear_combination 625*d*hb

theorem lift_four (hr : 2 ≤ r) (i : ℕ) :
    (4:ℤ)^(3^r*i) ≡ 1+3^r*3*16*i [ZMOD 3^r*81] := by
  have hd : (9:ℤ) ∣ 3^r := pow_dvd_pow (3:ℤ) hr
  rw [pow_mul]
  apply linear_power
  · induction r, hr using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      have hh := pow_dvd_pow (3:ℤ) hj
      rw [pow_succ,pow_succ (3:ℕ) j,pow_mul]
      exact cube_step hh (ih hh)
  · obtain ⟨d,h⟩ := hd
    rw [h]
    exact ⟨d*16^2,by ring⟩

theorem lift_sixteen (hr : 2 ≤ r) (i : ℕ) :
    (16:ℤ)^(5^r*i) ≡ 1+5^r*5*18*i [ZMOD 5^r*125] := by
  have hd : (25:ℤ) ∣ 5^r := pow_dvd_pow (5:ℤ) hr
  rw [pow_mul]
  apply linear_power
  · induction r, hr using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      have hh := pow_dvd_pow (5:ℤ) hj
      rw [pow_succ,pow_succ (5:ℕ) j,pow_mul]
      exact quintic_step hh (ih hh)
  · obtain ⟨d,h⟩ := hd
    rw [h]
    exact ⟨5*d*18^2,by ring⟩

end Detector
