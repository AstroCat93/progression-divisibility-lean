import Detectors.Isolation
import Detectors.TwoWeights

/-!
# Uniform integral bounds and the sharp weight-six divisor
-/
namespace Detector
open Finset
variable {s U A a L C p v X e z n : ℕ} {B : ℤ}

theorem sigma_pos (hn : 0 < n) (s : ℕ) : 0 < sigma s n := by
  rw [sigma,ArithmeticFunction.sigma_apply]
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr hn.ne',by simp⟩

theorem g_gap (H : Reduced A B U a L C) (hp : p.Prime) (hs : Odd s)
    (hz : 1 < z) (hc : z.Coprime p) (hd : p^e ∣ g s A B X) :
    p^(cost p s + e) ∣ sigma (s+2) U * gapProduct z s :=
  fixed_gap H hp hs hz hc ((g_pp H.pos hp hs).mp hd)

def globalBound (s U : ℕ) := sigma (s+2) U * gapProduct 2 s * gapProduct 3 s

theorem global_pos (hu : 0 < U) (hs : Odd s) : 0 < globalBound s U :=
  mul_pos (mul_pos (sigma_pos hu _) (gap_pos (by decide) hs)) (gap_pos (by decide) hs)

theorem global_dvd (H : Reduced A B U a L C) (hs : Odd s) (X : ℕ) :
    g s A B X ∣ globalBound s U := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  have hpe : p^e ∣ p^(cost p s+e) := pow_dvd_pow _ (by omega)
  unfold globalBound
  by_cases h2 : p = 2
  · subst p
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left (hpe.trans (g_gap H hp hs (by decide)
      (by decide : Nat.Coprime 3 2) hd)) _
  exact dvd_mul_of_dvd_left (hpe.trans (g_gap H hp hs (by decide)
    (Nat.coprime_two_left.mpr (hp.odd_of_ne_two h2)) hd)) _

theorem gap_six_two : gapProduct 2 1 = 3^4*5*7 := by decide

theorem gap_six_five : gapProduct 5 1 = 2^10*228501 := by decide

theorem first_dyadic_bound (H : Reduced A B U a L C)
    (h : Vanish 1 A B X (2^e)) : 2^e ∣ sigma 3 U * 2^10 := by
  have hd := fixed_gap H Nat.prime_two odd_one (by decide : 1 < 5) (by decide) h
  rw [gap_six_five,← mul_assoc] at hd
  exact ((show Nat.Coprime 2 228501 by decide).pow_left e).dvd_of_dvd_mul_right hd

theorem odd_six_bound (H : Reduced A B U a L C) (hp : p.Prime) (h2 : p ≠ 2)
    (hd : p^e ∣ g 1 A B X) : p^e ∣ sigma 3 U * 945 := by
  have h := g_gap H hp odd_one (by decide : 1 < 2)
    (Nat.coprime_two_left.mpr (hp.odd_of_ne_two h2)) hd
  rw [gap_six_two] at h
  by_cases h3 : p = 3
  · subst p
    rw [cost_three,pow_add,pow_one,show 3^4*5*7 = 3*945 by decide,
      mul_left_comm,Nat.mul_dvd_mul_iff_left (by decide)] at h
    exact h
  have hc := (Nat.coprime_primes hp Nat.prime_three).mpr h3
  rw [show 3^4*5*7 = 945*3 by decide,← mul_assoc,
    (hc.pow_left _).dvd_mul_right] at h
  exact (pow_dvd_pow p (show e ≤ cost p 1 + e by omega)).trans h

theorem first_uniform (H : Reduced A B U a L C) (X : ℕ) :
    g 1 A B X ∣ sigma 3 U * 483840 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases h2 : p = 2
  · subst p
    have h := first_dyadic_bound H ((g_pp H.pos hp odd_one).mp hd)
    rw [cost_two_first,pow_add,pow_one,show 2^10 = 2*512 by decide,
      mul_left_comm,Nat.mul_dvd_mul_iff_left (by decide)] at h
    exact h.trans (mul_dvd_mul (dvd_refl _) (by decide))
  exact (odd_six_bound H hp h2 hd).trans (mul_dvd_mul (dvd_refl _) (by decide))

theorem dyadic_pure_fixed (H : Reduced A B (2^v) a L C) (hd : 2^e ∣ joint A B X) :
    e ≤ 7 := by
  by_contra he
  have h8 : 2^8 ∣ joint A B X := (pow_dvd_pow 2 (show 8 ≤ e by omega)).trans hd
  have h5 := h8.trans (joint_dvd_g H.pos (show Odd 5 by decide))
  have h1 := h8.trans (joint_dvd_g H.pos odd_one)
  by_cases h2 : 2 ∣ a
  · rw [single_local H Nat.prime_two h2 (by decide),cost_two (by decide)] at h5
    rw [single_local H Nat.prime_two h2 odd_one,cost_two_first] at h1
    by_cases hv : v = 0
    · subst v
      rw [pow_zero] at h5 H
      have he' : 2^10 ∣ g 1 A B X := by
        rw [single_local H Nat.prime_two h2 odd_one, cost_two_first]
        exact h5.two_first (by decide)
      have hd' := first_dyadic_bound H ((g_pp H.pos Nat.prime_two odd_one).mp he')
      rw [cost_two_first] at hd'
      exact (by decide : ¬ 2^(1+10) ∣ sigma 3 1 * 2^10) hd'
    have hv' : 0 < v := Nat.pos_of_ne_zero hv
    have hc := Nat.Coprime.of_dvd_right h2 H.cop
    have j := h5.row Nat.prime_two H.ap H.cop hc (by rw [one_mul])
    have i := h1.row Nat.prime_two H.ap H.cop hc (by rw [one_mul])
    rcases pair16_sign hv' (by decide : 3 ≤ 5) hc (j.down (by decide)) with ht | ht
    · by_cases hv1 : v = 1
      · rw [hv1,pow_one] at j
        have := critical_bound (by decide : 5%4 = 1) hc ht j
        omega
      exact first_plus (by omega : 2 ≤ v) ht (i.down (by decide))
    · exact minus_bound hv' (by decide : 3 ≤ 5) (by decide) hc ht (j.down (by decide))
  obtain ⟨d,r,hl⟩ := exists_part Nat.prime_two H.lp
  rw [g_local H Nat.prime_two hl (by decide),cost_two (by decide)] at h5
  have h := h5 (d+1) ⟨by omega,fun ha => (h2 ha).elim⟩
  rw [← pow_add] at h
  have hv : 0 < v+(d+1) := by omega
  have hr : Row 5 (2^(v+(d+1))) 2 (3+8) 3 := fun _ hx =>
    h.K_free Nat.prime_two H.ap h2 ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left _)
      H.cop (by decide) hx
  have ht := pair16_sign hv (by decide : 3 ≤ 5) (by decide : Nat.Coprime 3 2) (hr.down (by decide))
  exact (by decide : ¬((↑(3:ℕ):ZMod 8) = 1 ∨ (↑(3:ℕ):ZMod 8) = 7)) ht

theorem prime_power_cap (hp : p.Prime) (α : ℕ) (hd : p^e ∣ g 1 (p^α) B X) :
    p^e ∣ 483840 := by
  obtain ⟨V,a,L,C,H⟩ := exists_reduced (pow_pos hp.pos α) B
  obtain ⟨v,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp (show V ∣ p^α from ⟨_,H.step⟩)
  exact ((sigma_pp_unit hp v (by decide : 0 < 3)).pow_left e).dvd_of_dvd_mul_left
    (hd.trans (first_uniform H X))

theorem prime_power_joint_cap (hp : p.Prime) (α : ℕ) (hd : p^e ∣ joint (p^α) B X) :
    p^e ∣ 120960 := by
  by_cases h2 : p = 2
  · subst p
    obtain ⟨V,a,L,C,H⟩ := exists_reduced (pow_pos hp.pos α) B
    obtain ⟨v,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp (show V ∣ 2^α from ⟨_,H.step⟩)
    exact (pow_dvd_pow 2 (dyadic_pure_fixed H hd)).trans (by decide)
  have h := prime_power_cap hp α (hd.trans (joint_dvd_g (pow_pos hp.pos _) odd_one))
  rw [show 483840 = 120960*2^2 by decide] at h
  exact (((Nat.coprime_two_right.mpr (hp.odd_of_ne_two h2)).pow_right 2).pow_left e).dvd_of_dvd_mul_right h

theorem reduced_cap (H : Reduced A B 1 a L C) (X : ℕ) :
    g 1 A B X ∣ 483840 ∧ joint A B X ∣ 120960 := by
  constructor
  · simpa only [show sigma 3 1 = 1 by decide,one_mul] using first_uniform H X
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases h2 : p = 2
  · subst p
    have h : Reduced A B (2^0) a L C := H
    exact (pow_dvd_pow 2 (dyadic_pure_fixed h hd)).trans (by decide)
  have h := odd_six_bound H hp h2 (hd.trans (joint_dvd_g H.pos odd_one))
  rw [show sigma 3 1 = 1 by decide,one_mul] at h
  exact h.trans (by decide)

end Detector
