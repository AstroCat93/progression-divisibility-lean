import Detectors.Grid

/-!
# Prime-power coordinates in residue rings
-/
namespace Detector
open Finset

variable {p g Q n w s : ℕ} {R : Type*} [CommRing R]

theorem sigma_succ (hp : p.Prime) (u g : ℕ) :
    sigma u (p^(g+1)) = 1 + p^u*sigma u (p^g) := by
  rw [sigma_pp _ hp,sigma_pp _ hp, sum_range_succ']
  simp only [pow_succ',pow_zero, mul_sum, add_comm]

theorem sigma_geom (hp : p.Prime) (u g : ℕ) :
    (1-(p : R)^u) * sigma u (p^g) = 1-(p : R)^u*((p : R)^g)^u := by
  induction g with
  | zero => simp [sigma, ArithmeticFunction.sigma_apply, Nat.divisors_one]
  | succ g ih =>
    rw [sigma_succ hp,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_pow,pow_succ,mul_pow]
    linear_combination (p : R)^u * ih

theorem sigma_small (hp : p.Prime) (u g : ℕ) (hw : Q ∣ p^u) :
    (sigma u (p^g) : ZMod Q) = 1 := by
  have he := sigma_geom (R := ZMod Q) hp u g
  rw [← Nat.cast_pow, (cast_zero_iff _ _).mpr hw] at he
  simpa using he

theorem sigma_mod_prime (hp : p.Prime) (g : ℕ) {u : ℕ} (hu : 0 < u) :
    (sigma u (p^g) : ZMod p) = 1 :=
  sigma_small hp u g (dvd_pow (dvd_refl _) hu.ne')

theorem moment_s2_first (h : ℕ) : moment 1 2 h = h*sigma 1 h := by
  rw [moment_swap]
  simpa only [pow_one] using moment_shift 1 1 h

theorem moment_s2 (hs : 2 ≤ s) (h : ℕ) :
    moment s 2 h = h^2*sigma (s-2) h := by
  simpa only [Nat.sub_add_cancel hs] using moment_shift (s-2) 2 h

theorem W_first (h : ℕ) (x y : R) :
    W 1 h x y = (sigma 1 h : R)*x*(1-h*y^2+(h : R)^2*x^2*y^2) - sigma 3 h*x^3 := by
  rw [W,moment_zero,moment_s2_first,moment_zero,moment_shift]
  push_cast
  ring

theorem K_first (h : ℕ) (x T : R) :
    K 1 h x T = (sigma 1 h : R)*((1+(h : R)^2*T^2)*(x^4+x^2*T) -
      h*(x^2*T^2+x^4*T)) - sigma 3 h*(x^6+T^3) := by
  rw [K,moment_zero,moment_s2_first,moment_zero,moment_shift]
  push_cast
  ring

theorem K_first_mod (hp : p.Prime) (hg : 0 < g) (x T : ZMod p) :
    K 1 (p^g) x T = x^4+x^2*T - (x^6+T^3) := by
  rw [K_first,sigma_mod_prime hp _ (by decide),sigma_mod_prime hp _ (by decide),
    Nat.cast_pow,ZMod.natCast_self,zero_pow hg.ne']
  ring

theorem high_second (hp : p.Prime) (hg : 0 < g) (hs : 3 ≤ s) (hw : w ≤ s) :
    (moment s 2 (p^g) : ZMod (p^w)) = ((p : ZMod (p^w))^g)^2 := by
  rw [moment_s2 (by omega), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  rw [sigma_succ hp, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow]
  have hz : ((p : ZMod (p^w))^(k+1))^2 * (p : ZMod (p^w))^(s-2) = 0 := by
    rw [← pow_mul, ← pow_add, ← Nat.cast_pow, cast_zero_iff]
    exact pow_dvd_pow _ (by omega)
  rw [mul_add, mul_one, ← mul_assoc, hz, zero_mul, add_zero]

theorem W_high (hp : p.Prime) (hg : 0 < g) (hs : 3 ≤ s) (hw : w ≤ s)
    (x y : ZMod (p^w)) :
    W s (p^g) x y = x^s * (1-x^2) * (1-((p : ZMod (p^w))^g)^2*y^2) := by
  rw [W,moment_zero,high_second hp hg hs hw,moment_zero,moment_shift,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_pow, sigma_small hp s g (pow_dvd_pow _ hw),
    sigma_small hp (s+2) g (pow_dvd_pow _ (by omega))]
  ring

theorem P_high (hp : p.Prime) (hg : 0 < g) (hs : 3 ≤ s) (hw : w ≤ s)
    (x y : ZMod (p^w)) :
    P s (p^g) x y = x^s * (1-x^2) * (1-((p : ZMod (p^w))^g)^2*y^2) +
      y^s * (1-y^2) * (1-((p : ZMod (p^w))^g)^2*x^2) := by
  rw [P, W_high hp hg hs hw, W_high hp hg hs hw]

theorem K_high (hp : p.Prime) (hg : 0 < g) (hs : 3 ≤ s) (hw : w ≤ s)
    (x T : ZMod (p^w)) :
    K s (p^g) x T =
      (1+((p : ZMod (p^w))^g)^2*T^2) * (x^(2*s+2)+x^2*T^s) -
      ((p : ZMod (p^w))^g)^2*(x^(2*s)*T^2+x^4*T^s) - (x^(2*s+4)+T^(s+2)) := by
  rw [K,moment_zero,high_second hp hg hs hw,moment_zero,moment_shift,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_pow, sigma_small hp s g (pow_dvd_pow _ hw),
    sigma_small hp (s+2) g (pow_dvd_pow _ (by omega))]
  ring

end Detector
