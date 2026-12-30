import Detectors.Base

/-!
# The four multiplicative coordinates

An independent link between the nonnegative factor-pair definition and the
two signed divisor-sum formulas. The signed identities hold in any commutative
ring, including integers and residue rings.
-/
namespace Detector
open Finset

def moment (u v n : ℕ) : ℕ :=
  (ArithmeticFunction.pow u * ArithmeticFunction.pow v) n

def sigma (u n : ℕ) := ArithmeticFunction.sigma u n

variable {n m p : ℕ}

theorem moment_eq (u v n : ℕ) :
    moment u v n = ∑ z ∈ n.divisorsAntidiagonal, z.1 ^ u * z.2 ^ v := by
  rw [moment, ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun z hz => ?_
  simp [ArithmeticFunction.pow_apply, Nat.left_ne_zero_of_mem_divisorsAntidiagonal hz,
    Nat.right_ne_zero_of_mem_divisorsAntidiagonal hz]

theorem moment_mul (u v : ℕ) (h : n.Coprime m) :
    moment u v (n*m) = moment u v n * moment u v m :=
  (ArithmeticFunction.isMultiplicative_pow.mul
    ArithmeticFunction.isMultiplicative_pow).map_mul_of_coprime h

theorem moment_swap (u v n : ℕ) : moment u v n = moment v u n := by
  rw [moment, moment, mul_comm]

@[simp] theorem moment_one (u v : ℕ) : moment u v 1 = 1 := by
  simp [moment_eq, Nat.divisorsAntidiagonal_one]

theorem moment_sum (u v n : ℕ) :
    moment u v n = ∑ i ∈ n.divisors, i ^ u * (n/i) ^ v := by
  rw [moment_eq]
  exact Nat.sum_divisorsAntidiagonal (fun a b => a ^ u * b ^ v)

theorem moment_zero (u n : ℕ) : moment u 0 n = sigma u n := by
  simp [moment_sum, sigma, ArithmeticFunction.sigma_apply]

theorem sigma_mul (u : ℕ) (h : n.Coprime m) :
    sigma u (n*m) = sigma u n * sigma u m :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

theorem moment_add (u v c n : ℕ) :
    moment (u+c) (v+c) n = n^c * moment u v n := by
  rw [moment_eq, moment_eq, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.mp hz).1, pow_add, pow_add, mul_pow]
  ring

theorem moment_shift (u v n : ℕ) :
    moment (u+v) v n = n^v * sigma u n := by
  simpa only [zero_add, moment_zero] using moment_add u 0 v n

theorem moment_pp (u v : ℕ) (hp : p.Prime) (j : ℕ) :
    moment u v (p^j) = ∑ i ∈ range (j+1), (p^i)^u * (p^(j-i))^v := by
  rw [moment_sum, Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.pow_div (Nat.le_of_lt_succ (mem_range.mp hi)) hp.pos]

theorem moment_prime (u v : ℕ) (hp : p.Prime) : moment u v p = p^u + p^v := by
  rw [moment_sum, hp.divisors, sum_pair hp.ne_one.symm, Nat.div_self hp.pos]
  simp [add_comm]

theorem moment_sq (u v : ℕ) (hp : p.Prime) :
    moment u v (p^2) = (p^2)^u + (p^2)^v + p^u * p^v := by
  rw [moment_pp u v hp]
  simp [sum_range_succ]
  ring

variable {R : Type*} [CommRing R]

theorem cast_phi (s : ℕ) {z : ℕ × ℕ} (hz : z ∈ n.divisorsAntidiagonal) :
    (phi s z.1 z.2 : R) =
      (z.1 : R)^s * ((z.1 : R)^2 - 1) * ((z.2 : R)^2 - 1) := by
  have h1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hz)
  have h2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hz)
  simp only [phi, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow 2 _ h1),
    Nat.cast_sub (Nat.one_le_pow 2 _ h2), Nat.cast_one, Nat.cast_pow]

theorem cast_num (s n : ℕ) :
    (num s n : R) = (moment s 0 n : R) - (moment s 2 n : R) -
      (moment (s+2) 0 n : R) + (moment (s+2) 2 n : R) := by
  simp only [num, moment_eq, Nat.cast_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [cast_phi s hz]
  simp only [Nat.cast_mul, Nat.cast_pow]
  ring

/-- The first line of equation (1), with division cleared. -/
theorem weight_six (n : ℕ) :
    (6 : ℤ) * coefficient 6 n = ((n : ℤ)^2 - n + 1) * sigma 1 n - sigma 3 n := by
  change (den 1 : ℤ) * b 1 n = _
  rw [← Nat.cast_mul, den_mul_b odd_one, cast_num, moment_zero, moment_zero,
    moment_swap 1 2, show moment 2 1 n = n^1 * sigma 1 n from moment_shift 1 1 n,
    moment_shift]
  push_cast
  ring

/-- The second line of equation (1), with division cleared. -/
theorem weight_ge_eight {k : ℕ} (hk : Even k) (h8 : 8 ≤ k) (n : ℕ) :
    (24 : ℤ) * coefficient k n = ((n : ℤ)^2 + 1) * sigma (k-5) n -
      (n : ℤ)^2 * sigma (k-7) n - sigma (k-3) n := by
  have hs := weight_odd hk (by omega)
  have hd : den (k-5) = 24 := if_neg (by omega)
  have hm : moment (k-5) 2 n = n^2 * sigma (k-7) n := by
    simpa only [show k-7+2 = k-5 by omega] using moment_shift (k-7) 2 n
  have h : (24 : ℤ) = (den (k-5) : ℤ) := by rw [hd]; rfl
  rw [coefficient, h, ← Nat.cast_mul, den_mul_b hs, cast_num, moment_zero, hm,
    moment_zero, moment_shift, show k-5+2 = k-3 by omega]
  push_cast
  ring

/-- One ordered contribution from a factor pair of the variable part. -/
def W (s h : ℕ) (x y : R) : R :=
  (moment s 0 h : R) * x^s - moment s 2 h * x^s * y^2 -
    moment (s+2) 0 h * x^(s+2) + moment (s+2) 2 h * x^(s+2) * y^2

/-- A complementary pair, including the formal evaluation at x = y. -/
def P (s h : ℕ) (x y : R) : R := W s h x y + W s h y x

/-- The single central term of a square. -/
def F (s h : ℕ) (z : R) := W s h z z

theorem P_self (s h : ℕ) (z : R) : P s h z z = 2 * F s h z := by
  rw [P, F, two_mul]

theorem W_sum (s h : ℕ) (x y : R) :
    W s h x y = ∑ z ∈ h.divisorsAntidiagonal,
      ((z.1 : R)*x)^s * (((z.1 : R)*x)^2-1) * (((z.2 : R)*y)^2-1) := by
  simp only [W, moment_eq, Nat.cast_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [Nat.cast_mul, Nat.cast_pow]
  ring

theorem W_one (s : ℕ) (x y : R) :
    W s 1 x y = x^s * (x^2-1) * (y^2-1) := by
  simp [W_sum, Nat.divisorsAntidiagonal_one]

theorem P_one (s : ℕ) (x y : R) :
    P s 1 x y = (x^s + y^s) * (x^2-1) * (y^2-1) := by
  rw [P, W_one, W_one]
  ring

theorem W_prime (s : ℕ) (hp : p.Prime) (x y : R) :
    W s p x y = x^s * (x^2-1) * (((p : R)*y)^2-1) +
      ((p : R)*x)^s * (((p : R)*x)^2-1) * (y^2-1) := by
  simp only [W, moment_prime _ _ hp, Nat.cast_add, Nat.cast_pow]
  ring

theorem W_at_one (s h : ℕ) : W s h (1 : R) 1 = num s h := by
  simp only [W, one_pow, mul_one, cast_num]

theorem num_mul (s : ℕ) (hc : n.Coprime m) :
    (num s (n*m) : R) =
      ∑ z ∈ m.divisorsAntidiagonal, W s n (z.1 : R) z.2 := by
  simp only [cast_num, moment_mul _ _ hc, Nat.cast_mul, W, sum_add_distrib,
    sum_sub_distrib, ← mul_assoc, ← mul_sum]
  simp only [moment_eq _ _ m, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, pow_zero, mul_one]
  simp only [mul_assoc, ← mul_sum]

theorem num_zero (s : ℕ) (hc : n.Coprime m)
    (hP : ∀ x y, x*y = m → P s n (x : R) y = 0)
    (hF : ∀ z, z*z = m → F s n (z : R) = 0) : (num s (n*m) : R) = 0 := by
  rw [num_mul s hc]
  refine sum_involution (fun z _ => z.swap) ?_ ?_ ?_ ?_
  · exact fun z hz => hP z.1 z.2 (Nat.mem_divisorsAntidiagonal.mp hz).1
  · rintro ⟨x,y⟩ hz hne he
    have h : y = x := congrArg Prod.fst he
    subst y
    exact hne (hF _ (Nat.mem_divisorsAntidiagonal.mp hz).1)
  · intro z hz
    obtain ⟨h,h'⟩ := Nat.mem_divisorsAntidiagonal.mp hz
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mul_comm z.2 z.1).trans h,h'⟩
  · exact fun _ _ => rfl

end Detector
