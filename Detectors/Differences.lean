import Detectors.Moments

/-!
# Subtracting a single-prime input

These are exact identities in arbitrary commutative rings. They also
explain the two different tests, with no division by two.
-/
namespace Detector

variable {R : Type*} [CommRing R] {h l r : ℕ}

theorem num_prime (s : ℕ) (hl : l.Prime) (hc : h.Coprime l) :
    (num s (h*l) : R) = W s h (l : R) 1 + W s h 1 (l : R) := by
  simp only [cast_num, moment_mul _ _ hc, moment_prime _ _ hl, W, Nat.cast_mul,
    Nat.cast_add, Nat.cast_pow]
  ring

theorem num_two (s : ℕ) (hl : l.Prime) (hr : r.Prime) (hc : h.Coprime l)
    (hd : h.Coprime r) (hne : l ≠ r) :
    (num s (h*(l*r)) : R) =
      W s h ((l : R)*r) 1 + W s h 1 ((l : R)*r) + P s h (l : R) r := by
  simp only [cast_num, moment_mul _ _ (hc.mul_right hd),
    moment_mul _ _ ((Nat.coprime_primes hl hr).mpr hne), moment_prime _ _ hl,
    moment_prime _ _ hr, P, W, Nat.cast_mul, Nat.cast_add, Nat.cast_pow]
  ring

theorem num_square (s : ℕ) (hl : l.Prime) (hc : h.Coprime l) :
    (num s (h*(l*l)) : R) =
      W s h ((l : R)*l) 1 + W s h 1 ((l : R)*l) + F s h (l : R) := by
  rw [← sq]
  simp only [cast_num, moment_mul _ _ (hc.pow_right 2), moment_sq _ _ hl,
    F, W, Nat.cast_mul, Nat.cast_add, Nat.cast_pow]
  ring

/-- Local tests using natural representatives of units modulo lcm(a,Q).
The multiplicative offset o avoids any choice of inverse modulo a. -/
def Tests (s h a o C Q : ℕ) : Prop :=
  (∀ x y : ℕ, x.Coprime (a*Q) → y.Coprime (a*Q) →
    o*(x*y) ≡ C [MOD a] → P s h (x : ZMod Q) y = 0) ∧
  (∀ z : ℕ, z.Coprime (a*Q) → o*(z*z) ≡ C [MOD a] → F s h (z : ZMod Q) = 0)

variable {s a o C Q t : ℕ}

theorem Tests.apply (H : Tests s h a o C Q) (hc : h.Coprime t)
    (ht : t.Coprime (a*Q)) (he : o*t ≡ C [MOD a]) : Q ∣ num s (h*t) := by
  rw [← cast_zero_iff]
  apply num_zero s hc
  · rintro x y rfl
    exact H.1 _ _ (Nat.coprime_mul_iff_left.mp ht).1 (Nat.coprime_mul_iff_left.mp ht).2 he
  · rintro z rfl
    exact H.2 _ (Nat.coprime_mul_iff_left.mp ht).1 he

theorem Tests.of_odd (hQ : Odd Q)
    (hP : ∀ x y : ℕ, x.Coprime (a*Q) → y.Coprime (a*Q) →
      o*(x*y) ≡ C [MOD a] → P s h (x : ZMod Q) y = 0) :
    Tests s h a o C Q := by
  refine ⟨hP, fun z hz he => ?_⟩
  have h := hP z z hz hz he
  rw [P_self] at h
  have hu : IsUnit (2 : ZMod Q) := by
    norm_cast
    exact (ZMod.isUnit_iff_coprime 2 Q).mpr (Nat.coprime_two_left.mpr hQ)
  exact (hu.mul_right_inj).mp (h.trans (mul_zero _).symm)

end Detector
