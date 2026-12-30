import Detectors.Moments
import Mathlib.FieldTheory.Finite.Basic

/-!
# Removing lower bounds at auxiliary primes

A block of exponents preserves each coordinate and the progression.
This yields genuinely arbitrary cutoffs, even before using primes in progressions.
-/
namespace Detector
open Finset

variable {r m Q L N : ℕ}

theorem sigma_pp (u : ℕ) (hr : r.Prime) (i : ℕ) :
    sigma u (r^i) = ∑ j ∈ range (i+1), (r^u)^j := by
  rw [sigma, ArithmeticFunction.sigma_apply, Nat.sum_divisors_prime_pow hr]
  refine sum_congr rfl fun j _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm]

theorem sum_geometric_period (x : ZMod Q) (hx : x^N = 1) (k : ℕ) :
    ∑ j ∈ range (N*k), x^j = (k : ZMod Q) * ∑ j ∈ range N, x^j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [pow_add, pow_mul, hx, one_pow, one_mul, Nat.cast_succ]
    ring

theorem zero_block (x : ZMod Q) (hx : x^N = 1) :
    ∑ j ∈ range (N*Q), x^j = 0 := by
  rw [sum_geometric_period x hx, ZMod.natCast_self, zero_mul]

def period (L Q : ℕ) := L.totient * Q

theorem period_pos (hL : 0 < L) (hQ : 0 < Q) : 0 < period L Q :=
  mul_pos (Nat.totient_pos.mpr hL) hQ

theorem period_modeq (hc : r.Coprime L) (Q : ℕ) :
    r ^ period L Q ≡ 1 [MOD L] := by
  rw [period, pow_mul]
  simpa using (Nat.ModEq.pow_totient hc).pow Q

theorem period_cast (hc : r.Coprime L) (hd : Q ∣ L) :
    (r : ZMod Q) ^ period L Q = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod Q), ZMod.natCast_eq_natCast_iff]
  exact (period_modeq hc Q).of_dvd hd

theorem period_power (hc : r.Coprime L) (hd : Q ∣ L) (u : ℕ) :
    ((r : ZMod Q)^u)^L.totient = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  suffices (r : ZMod Q)^L.totient = 1 by rw [this, one_pow]
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod Q), ZMod.natCast_eq_natCast_iff]
  exact (Nat.ModEq.pow_totient hc).of_dvd hd

theorem sigma_period (hr : r.Prime) (hc : r.Coprime L) (hd : Q ∣ L) (u i : ℕ) :
    (sigma u (r^(i+period L Q)) : ZMod Q) = sigma u (r^i) := by
  rw [sigma_pp u hr, sigma_pp u hr, add_comm i, add_assoc, Nat.cast_sum, Nat.cast_sum]
  simp only [Nat.cast_pow, sum_range_add, pow_add, pow_mul, period,
    zero_block _ (period_power hc hd u), period_power hc hd u, one_pow, one_mul, zero_add]

theorem moment_period (hr : r.Prime) (hc : r.Coprime L) (hd : Q ∣ L) (u v i : ℕ) :
    (moment u v (r^(i+period L Q)) : ZMod Q) = moment u v (r^i) := by
  suffices ∀ a b : ℕ, (moment (a+b) b (r^(i+period L Q)) : ZMod Q) =
      moment (a+b) b (r^i) by
    rcases le_total v u with h | h
    · simpa only [Nat.sub_add_cancel h] using this (u-v) v
    · rw [moment_swap u v, moment_swap u v]
      simpa only [Nat.sub_add_cancel h] using this (v-u) u
  intro a b
  rw [moment_shift, moment_shift, Nat.cast_mul, Nat.cast_mul, sigma_period hr hc hd]
  simp only [Nat.cast_pow, Nat.cast_mul, pow_add, period_cast hc hd, mul_one]

theorem moment_zero_block (hr : r.Prime) (hc : r.Coprime L) (hd : Q ∣ L)
    (hpos : 0 < period L Q) (u v : ℕ) :
    (moment u v (r^(period L Q - 1)) : ZMod Q) = 0 := by
  suffices ∀ a b : ℕ, (moment (a+b) b (r^(period L Q - 1)) : ZMod Q) = 0 by
    rcases le_total v u with h | h
    · simpa only [Nat.sub_add_cancel h] using this (u-v) v
    · rw [moment_swap u v]
      simpa only [Nat.sub_add_cancel h] using this (v-u) u
  intro a b
  rw [moment_shift, Nat.cast_mul, sigma_pp a hr, Nat.sub_add_cancel hpos, Nat.cast_sum]
  simp only [Nat.cast_pow, period, zero_block _ (period_power hc hd a), mul_zero]

theorem moment_adjoin (_hL : 0 < L) (hd : Q ∣ L)
    (u v : ℕ) (hr : 0 < r) (hc : r.Coprime L) (hm : 0 < m) :
    (moment u v (m*r^period L Q) : ZMod Q) = moment u v m := by
  induction r using Nat.recOnMul generalizing m with
  | h0 => omega
  | h1 => simp
  | hp r hp =>
    obtain ⟨i,t,ht,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' r hp.ne_one
    have hrt := hp.coprime_iff_not_dvd.mpr ht
    rw [he, mul_right_comm, ← pow_add, moment_mul _ _ (hrt.pow_left _),
      moment_mul _ _ (hrt.pow_left _), Nat.cast_mul, Nat.cast_mul, moment_period hp hc hd]
  | h a b ha hb =>
    obtain ⟨ha',hb'⟩ := Nat.coprime_mul_iff_left.mp hc
    have ha0 := Nat.pos_of_ne_zero (fun he : a = 0 => by simp [he] at hr)
    have hb0 := Nat.pos_of_ne_zero (fun he : b = 0 => by simp [he] at hr)
    rw [mul_pow, ← mul_assoc, hb hb0 hb' (by positivity), ha ha0 ha' hm]

theorem num_adjoin (hL : 0 < L) (hd : Q ∣ L) (s : ℕ) (hr : 0 < r)
    (hc : r.Coprime L) (hm : 0 < m) :
    (num s (m*r^period L Q) : ZMod Q) = num s m := by
  simp only [cast_num, moment_adjoin hL hd _ _ hr hc hm]

/-- One may impose the extra condition r ∣ n and an arbitrary cutoff without
changing the residues of the numerator modulo Q or the index modulo A. -/
theorem move_index {A : ℕ} (hA : 0 < A) (hQ : 0 < Q) (s X : ℕ)
    (hr : 0 < r) (hc : r.Coprime (A*Q)) (hm : 0 < m) :
    ∃ n, 0 < n ∧ X ≤ n ∧ r ∣ n ∧ n ≡ m [MOD A] ∧
      (num s n : ZMod Q) = num s m := by
  let L := A*Q
  have hL : 0 < L := mul_pos hA hQ
  let t := 1 + L*X
  have ht : 0 < t := by unfold t; omega
  have ht' : t.Coprime L := (Nat.coprime_add_mul_left_left 1 L X).mpr (Nat.coprime_one_left L)
  have hrt : (r*t).Coprime L := Nat.coprime_mul_iff_left.mpr ⟨hc,ht'⟩
  have hJ := period_pos hL hQ
  refine ⟨m*(r*t)^period L Q, by positivity, ?_, ?_, ?_,
    num_adjoin hL (dvd_mul_left Q A) s (mul_pos hr ht) hrt hm⟩
  · calc
      X ≤ t := (Nat.le_mul_of_pos_left X hL).trans (by unfold t; omega)
      _ ≤ r*t := Nat.le_mul_of_pos_left t hr
      _ ≤ (r*t)^period L Q := Nat.le_self_pow hJ.ne' _
      _ ≤ _ := Nat.le_mul_of_pos_left _ hm
  · exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right r t) hJ.ne') m
  · simpa only [mul_one] using
      ((period_modeq hrt Q).of_dvd (dvd_mul_right A Q)).mul_left m

variable {A s X Y : ℕ} {B : ℤ}

theorem g_tail_dvd (hA : 0 < A) (hs : Odd s) (B : ℤ) (X Y : ℕ) :
    g s A B X ∣ g s A B Y := by
  let Q := den s * g s A B X
  have hQ : 0 < Q := mul_pos (den_pos s) (g_pos hA hs B X)
  apply (dvd_g_iff hA hs).mpr
  rintro n ⟨hn,_,he⟩
  obtain ⟨m,hm,hx,_,hmod,h⟩ := move_index hA hQ s X zero_lt_one (Nat.coprime_one_left _) hn
  have ht : Tail A B X m := ⟨hm,hx,(Int.natCast_modEq_iff.mpr hmod).trans he⟩
  have hd : Q ∣ num s m :=
    (dvd_b hs m _).mp ((dvd_g_iff hA hs).mp (dvd_refl _) _ ht)
  exact (dvd_b hs n _).mpr ((cast_zero_iff Q _).mp (h.symm.trans ((cast_zero_iff Q _).mpr hd)))

theorem g_tail (hA : 0 < A) (hs : Odd s) (B : ℤ) (X Y : ℕ) :
    g s A B X = g s A B Y :=
  Nat.dvd_antisymm (g_tail_dvd hA hs B X Y) (g_tail_dvd hA hs B Y X)

theorem joint_tail (hA : 0 < A) (B : ℤ) (X Y : ℕ) :
    joint A B X = joint A B Y := by
  have aux (x y : ℕ) : joint A B x ∣ joint A B y := by
    apply (dvd_joint_iff hA).mpr
    intro s hs
    rw [g_tail hA hs B y x]
    exact joint_dvd_g hA hs
  exact Nat.dvd_antisymm (aux _ _) (aux _ _)

end Detector
