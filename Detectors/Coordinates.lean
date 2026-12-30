import Detectors.Failure
import Detectors.Uniform

/-!
# Identification of the reduced coordinates

The executable chooses a nonnegative representative of the signed
quotient. This leaves the reduced progression unchanged.
-/
namespace Detector
open Finset
variable {A a U L C p : ℕ} {B : ℤ}

theorem Reduced.gcd_eq (H : Reduced A B U a L C) : A.gcd B.natAbs = U*L := by
  have h0 : A.gcd B.natAbs = A.gcd (U*C) := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((H.transfer_dvd
        (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((H.transfer_dvd
      (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))
  rw [h0,H.step,Nat.gcd_mul_left,H.cop.symm.gcd_mul_left_cancel,Nat.gcd_eq_left H.lower]

theorem Reduced.a_eq (H : Reduced A B U a L C) : a = A / A.gcd B.natAbs := by
  rw [H.gcd_eq,H.step,show U*(a*L) = U*L*a by ring,Nat.mul_div_cancel_left _ (mul_pos H.up H.lp)]

theorem Reduced.L_eq (H : Reduced A B U a L C) : L = A.gcd B.natAbs / U := by
  rw [H.gcd_eq,Nat.mul_div_cancel_left _ H.up]

theorem Reduced.support_eq (H : Reduced A B U a L C) :
    U = ∏ p ∈ a.primeFactors, p^padicValNat p (A.gcd B.natAbs) := by
  have hsub : U.primeFactors ⊆ a.primeFactors := by
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h.1,H.fixed p h.1 h.2.1,H.ap.ne'⟩
  calc
    U = ∏ p ∈ U.primeFactors, p ^ U.factorization p :=
      (Nat.factorization_prod_pow_eq_self H.up.ne').symm
    _ = ∏ p ∈ a.primeFactors, p ^ U.factorization p := by
      apply prod_subset hsub
      intro p hp h
      have hn : ¬ p ∣ U := fun h' => h (Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primeFactors.mp hp).1,h',H.up.ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hn,pow_zero]
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      have h := Nat.mem_primeFactors.mp hp
      letI : Fact p.Prime := ⟨h.1⟩
      have hc := Nat.Coprime.of_dvd_right h.2.1 H.la
      rw [Nat.factorization_def _ h.1,H.gcd_eq,padicValNat.mul H.up.ne' H.lp.ne',
        padicValNat.eq_zero_of_not_dvd (h.1.coprime_iff_not_dvd.mp hc.symm),add_zero]

theorem Reduced.quotient (H : Reduced A B U a L C) :
    (U:ℤ) ∣ B ∧ (C:ℤ) ≡ B/U [ZMOD ↑(a*L:ℕ)] := by
  have hd : U ∣ A := by rw [H.step];exact dvd_mul_right _ _
  have hh : (U:ℤ) ∣ B := Int.natCast_dvd.mpr ((H.transfer_dvd hd).mpr (dvd_mul_right _ _))
  refine ⟨hh,?_⟩
  have h := Int.modEq_iff_dvd.mp H.shift
  rw [H.step,Nat.cast_mul,Nat.cast_mul (m:=U)] at h
  rw [Int.modEq_iff_dvd,← mul_dvd_mul_iff_left (by exact_mod_cast H.up.ne' : (U:ℤ) ≠ 0),
    mul_sub,Int.mul_ediv_cancel' hh]
  exact h

theorem Reduced.unit_core (H : Reduced A B U a L C) (hc : B.natAbs.Coprime A) :
    U = 1 := Nat.eq_one_of_mul_eq_one_right (H.gcd_eq.symm.trans hc.symm.gcd_eq_one)

theorem uniform_reduced {s : ℕ} (hp : p.Prime) (ha : 0 < A) (hc : B.natAbs.Coprime A)
    (hs : Odd s) (X : ℕ) : padicValNat p (g s A B X) ≤ cap p s := by
  obtain ⟨U,a,L,C,H⟩ := exists_reduced ha B
  have h := uniform_bound H hp hs X
  rw [H.unit_core hc,show sigma (s+2) 1 = 1 by rw [← moment_zero,moment_one],padicValNat.one,zero_add] at h
  exact h

theorem uniform_pure {s : ℕ} (hp : p.Prime) (v : ℕ) (B : ℤ) (hs : Odd s) (X : ℕ) :
    padicValNat p (g s (p^v) B X) ≤ cap p s := by
  obtain ⟨U,a,L,C,H⟩ := exists_reduced (pow_pos hp.pos v) B
  have h := uniform_bound H hp hs X
  obtain ⟨i,_,he⟩ := (Nat.dvd_prime_pow hp).mp (show U ∣ p^v from ⟨_,H.step⟩)
  have hd : ¬p ∣ sigma (s+2) (p^i) := by
    letI : Fact p.Prime := ⟨hp⟩
    rw [← cast_zero_iff,sigma_mod_prime hp _ (by omega)]
    exact one_ne_zero
  rwa [he,padicValNat.eq_zero_of_not_dvd hd,zero_add] at h

theorem coefficient_one (k : ℕ) : coefficient k 1 = 0 := by
  simp [coefficient,b,num,Nat.divisorsAntidiagonal_one,phi]

end Detector
