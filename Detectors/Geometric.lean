import Detectors.Gamma

/-!
# Monic recurrences without invertibility assumptions

Elimination of one exponential ratio at a time. No division or distinctness
hypothesis enters, even for coincident or nonunit ratios in a residue ring.
-/
namespace Detector
open Finset

variable {ι : Type*} {R : Type*} [CommRing R] {p e U A a L C X : ℕ} {B : ℤ}

theorem geometric_zero (S : Finset ι) (r c : ι → R)
    (H : ∀ i < S.card, ∑ j ∈ S, c j * r j^i = 0) :
    ∀ i : ℕ, ∑ j ∈ S, c j * r j^i = 0 := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert b S hb ih =>
    have he (i : ℕ) :
        ∑ j ∈ S, (c j * (r j-r b)) * r j^i =
          (∑ j ∈ insert b S, c j*r j^(i+1)) - r b*(∑ j ∈ insert b S, c j*r j^i) := by
      rw [sum_insert hb,sum_insert hb,mul_add,sub_add_eq_sub_sub,add_sub_right_comm,
        pow_succ,show c b*(r b^i*r b) = r b*(c b*r b^i) by ring,
        sub_self,zero_add,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl (fun j _ => by ring)
    have H' : ∀ i < S.card, ∑ j ∈ S, (c j*(r j-r b)) * r j^i = 0 := by
      intro i hi
      rw [he,H _ (by rw [card_insert_of_not_mem hb];omega),
        H _ (by rw [card_insert_of_not_mem hb];omega),mul_zero,sub_zero]
    intro i
    induction i with
    | zero => exact H _ (by rw [card_insert_of_not_mem hb]; omega)
    | succ i hii =>
      have h := ih _ H' i
      rwa [he,hii,mul_zero,sub_zero] at h

theorem extrapolate (S : Finset ι) (r c : ι → R) (F : ℕ → R)
    (he : ∀ i, F i = ∑ j ∈ S, c j * r j^i)
    (H : ∀ i < S.card, F i = 0) : ∀ i, F i = 0 := by
  intro i
  rw [he]
  exact geometric_zero S r c (fun j hj => (he j).symm.trans (H j hj)) i

theorem gammaStar_iff {Q : ℕ} :
    Q ∣ gammaStar U ↔ ∀ s, Odd s → Q ∣ sigma s U := by
  rw [gammaStar, Finset.dvd_gcd_iff]
  constructor
  · intro h s hs
    obtain ⟨i,rfl⟩ := hs
    rw [← cast_zero_iff]
    apply extrapolate U.divisors (fun d => (d:ZMod Q)^2) (fun d => (d:ZMod Q))
      (fun j => (sigma (2*j+1) U : ZMod Q)) _ _ i
    · intro j
      simp only [sigma,ArithmeticFunction.sigma_apply,Nat.cast_sum,Nat.cast_pow]
      exact sum_congr rfl fun _ _ => by ring
    · exact fun j hj => (cast_zero_iff _ _).mpr (h j (mem_range.mpr hj))
  · exact fun h i _ => h _ ⟨i,rfl⟩

theorem joint_external (H : Reduced A B U a L C) (hp : p.Prime)
    (h5 : 5 ≤ p) (ha : ¬p ∣ a) : p^e ∣ joint A B X ↔ p^e ∣ gammaStar U :=
  (joint_external_all H hp h5 ha).trans gammaStar_iff.symm

def headTerm (d t : ℕ) (x y : R) : R :=
  ((d:R)*x)^3 * (((d:R)*x)^2-1) * (((t:R)*y)^2-1)

theorem W_weights (h i : ℕ) (x y : R) :
    W (2*i+3) h x y =
      ∑ d ∈ h.divisors, headTerm d (h/d) x y * (((d:R)*x)^2)^i := by
  rw [W_sum,Nat.sum_divisorsAntidiagonal
    (fun d e => ((d:R)*x)^(2*i+3) * (((d:R)*x)^2-1) * (((e:R)*y)^2-1))]
  refine sum_congr rfl fun d _ => ?_
  unfold headTerm
  ring

theorem F_weights (h : ℕ) (z : R)
    (H : ∀ i < tau h, F (2*i+3) h z = 0) :
    ∀ i, F (2*i+3) h z = 0 :=
  extrapolate h.divisors (fun d => ((d:R)*z)^2) (fun d => headTerm d (h/d) z z)
    (fun i => F (2*i+3) h z) (fun i => W_weights h i z z) H

theorem P_weights (h : ℕ) (x y : R)
    (H : ∀ i < 2*tau h, P (2*i+3) h x y = 0) :
    ∀ i, P (2*i+3) h x y = 0 := by
  apply extrapolate (univ (α := Bool) ×ˢ h.divisors)
    (fun z => ((z.2:R)*(if z.1 then x else y))^2)
    (fun z => headTerm z.2 (h/z.2) (if z.1 then x else y) (if z.1 then y else x))
  · intro i
    simp [sum_product,Fintype.sum_bool,P,W_weights]
  · simpa only [card_product,card_univ,Fintype.card_bool,tau] using H

end Detector
