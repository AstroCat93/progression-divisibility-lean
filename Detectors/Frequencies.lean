import Detectors.Stride
import Detectors.Orbits

/-!
# The short rows in the three lists
-/
namespace Detector
open Finset

variable {R : Type*} [CommRing R] {s h : ℕ} {x y z r t : R}

theorem P_symm (s h : ℕ) (x y : R) : P s h x y = P s h y x := add_comm _ _

theorem P_neg (hs : Odd s) (h : ℕ) (x y : R) : P s h (-x) (-y) = -P s h x y := by
  unfold P W
  rw [hs.neg_pow,hs.neg_pow,(hs.add_even even_two).neg_pow,(hs.add_even even_two).neg_pow]
  ring

theorem F_neg (hs : Odd s) (h : ℕ) (x : R) : F s h (-x) = -F s h x := by
  unfold F W
  rw [hs.neg_pow,(hs.add_even even_two).neg_pow]
  ring

theorem P_opp (hs : Odd s) (h : ℕ) (x : R) : P s h x (-x) = 0 := by
  unfold P W
  rw [hs.neg_pow,(hs.add_even even_two).neg_pow]
  ring

theorem K_neg (s h : ℕ) (x t : R) : K s h (-x) t = K s h x t := by
  unfold K
  simp only [pow_add,pow_mul,neg_sq,Even.neg_pow (by decide : Even 4)]

theorem K_x (H : ∀ i < 6, K s h (z^i) t = 0) : ∀ i, K s h (z^i) t = 0 := by
  let A : R := moment s 0 h
  let B : R := moment s 2 h
  let C : R := moment (s+2) 0 h
  let D : R := moment (s+2) 2 h
  apply extrapolate (univ : Finset (Fin 6))
    ![z^(2*s+2),z^2,z^(2*s),z^4,z^(2*s+4),1]
    ![A+D*t^2,(A+D*t^2)*t^s,-B*t^2,-B*t^s,-C,-C*t^(s+2)]
  · intro i
    simp [Fin.sum_univ_succ,K,A,B,C,D]
    ring
  · simpa using H

theorem K_t (H : ∀ i < 4, K s h x (t*r^i) = 0) : ∀ i, K s h x (t*r^i) = 0 := by
  let A : R := moment s 0 h
  let B : R := moment s 2 h
  let C : R := moment (s+2) 0 h
  let D : R := moment (s+2) 2 h
  apply extrapolate (univ : Finset (Fin 4))
    ![1,r^2,r^s,r^(s+2)]
    ![A*x^(2*s+2)-C*x^(2*s+4),(D*x^(2*s+2)-B*x^(2*s))*t^2,
      (A*x^2-B*x^4)*t^s,(D*x^2-C)*t^(s+2)]
  · intro i
    simp [Fin.sum_univ_succ,K,A,B,C,D]
    ring
  · simpa using H

theorem P_x (H : ∀ i < 4, P s h (x*r^i) y = 0) : ∀ i, P s h (x*r^i) y = 0 := by
  let A : R := moment s 0 h
  let B : R := moment s 2 h
  let C : R := moment (s+2) 0 h
  let D : R := moment (s+2) 2 h
  apply extrapolate (univ : Finset (Fin 4))
    ![1,r^2,r^s,r^(s+2)]
    ![A*y^s-C*y^(s+2),(-B*y^s+D*y^(s+2))*x^2,(A-B*y^2)*x^s,(-C+D*y^2)*x^(s+2)]
  · intro i
    simp [Fin.sum_univ_succ,P,W,A,B,C,D]
    ring
  · simpa using H

theorem F_x (H : ∀ i < 3, F s h (x*r^i) = 0) : ∀ i, F s h (x*r^i) = 0 := by
  let A : R := moment s 0 h
  let B : R := moment s 2 h
  let C : R := moment (s+2) 0 h
  let D : R := moment (s+2) 2 h
  apply extrapolate (univ : Finset (Fin 3))
    ![r^s,r^(s+2),r^(s+4)] ![A*x^s,(-B-C)*x^(s+2),D*x^(s+4)]
  · intro i
    simp [Fin.sum_univ_succ,F,W,A,B,C,D]
    ring
  · simpa using H

theorem P_strip (s h : ℕ) (z x y : R)
    (H : ∀ i < 4, ∀ l < 4, P s h (x*z^i) (y*z^l) = 0) :
    ∀ i l : ℕ, P s h (x*z^i) (y*z^l) = 0 := by
  intro i l
  refine P_x (fun j hj => ?_) i
  rw [P_symm]
  exact P_x (fun k hk => (P_symm _ _ _ _).trans (H j hj k hk)) l

theorem K_weights (h : ℕ) (hx : IsUnit x)
    (H : ∀ i < 2*tau h, K (2*i+3) h x t = 0) :
    ∀ i, K (2*i+3) h x t = 0 := by
  obtain ⟨b,hb⟩ := hx.exists_right_inv
  have he : t = x*(b*t) := by rw [← mul_assoc,hb,one_mul]
  have hK (s : ℕ) : K s h x t = 0 ↔ P s h x (b*t) = 0 := by
    conv_lhs => arg 1; arg 4; rw [he]
    rw [K_eq,(hx.pow _).mul_right_eq_zero]
  exact fun i => (hK _).mpr (P_weights _ _ _ (fun j hj => (hK _).mp (H j hj)) i)

end Detector
