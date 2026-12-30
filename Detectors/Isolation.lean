import Detectors.Gamma

/-!
# Isolating the leading coefficient

Apply an arbitrary polynomial in the forward shift and then specialize to
the product killing the other frequencies. Using a finset of gaps removes
the repeated frequencies at s=1.
-/
namespace Detector
open Finset Polynomial
variable {R : Type*} [CommRing R] {s h p w t z U a L A d e X₀ C₀ a₀ : ℕ} {B : ℤ}

def gaps (s : ℕ) : Finset ℕ := {2,4,2*s,2*s+2,2*s+4}

def gapProduct (z s : ℕ) := ∏ i ∈ gaps s, (z^i-1)

theorem gap_bounds (hs : Odd s) {i : ℕ} (hi : i ∈ gaps s) :
    0 < i ∧ i ≤ 2*s+4 := by
  have hp := hs.pos
  simp only [gaps,mem_insert,mem_singleton] at hi
  omega

theorem gap_pos (hz : 1 < z) (hs : Odd s) : 0 < gapProduct z s := by
  apply Finset.prod_pos
  intro i hi
  exact Nat.sub_pos_of_lt (one_lt_pow₀ hz (gap_bounds hs hi).1.ne')

/-- The polynomial functional attached to the fixed-product row. -/
def shifted (s h : ℕ) (x T : R) (f : R → R) :=
  ((moment s 0 h:R) + moment (s+2) 2 h*T^2) * (f (x^(2*s+2)) + f (x^2)*T^s) -
  moment s 2 h * (f (x^(2*s))*T^2 + f (x^4)*T^s) -
  moment (s+2) 0 h * (f (x^(2*s+4)) + f (x^0)*T^(s+2))

theorem shifted_zero (x T : R) (H : ∀ i : ℕ, K s h (x^i) T = 0) (f : R[X]) :
    shifted s h x T (fun z => eval z f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [shifted,eval_add] at *
    linear_combination hf+hg
  | monomial i b =>
    simp only [shifted,eval_monomial]
    have he := H i
    unfold K at he
    have hm (j : ℕ) : (x^i)^j = (x^j)^i := by rw [← pow_mul,← pow_mul,mul_comm]
    simp only [hm] at he
    linear_combination b*he

theorem isolate (x T : R) (H : ∀ i : ℕ, K s h (x^i) T = 0) :
    (sigma (s+2) h:R) * ∏ i ∈ gaps s, (x^(2*s+4)-x^(2*s+4-i)) = 0 := by
  let f : R[X] := ∏ i ∈ gaps s, (X - Polynomial.C (x^(2*s+4-i)))
  have he (z : R) : eval z f = ∏ i ∈ gaps s, (z-x^(2*s+4-i)) := by
    simp only [f,eval_prod,eval_sub,eval_X,eval_C]
  have root (i j : ℕ) (hi : i ∈ gaps s) (hj : 2*s+4-i = j) : eval (x^j) f = 0 := by
    rw [he]
    exact Finset.prod_eq_zero hi (by rw [hj, sub_self])
  have hv := shifted_zero x T H f
  rw [shifted,root 2 _ (by simp [gaps]) (show 2*s+4-2 = 2*s+2 by omega),
    root (2*s+2) _ (by simp [gaps]) (show 2*s+4-(2*s+2) = 2 by omega),
    root 4 _ (by simp [gaps]) (show 2*s+4-4 = 2*s by omega),
    root (2*s) _ (by simp [gaps]) (show 2*s+4-2*s = 4 by omega),
    root (2*s+4) _ (by simp [gaps]) (show 2*s+4-(2*s+4) = 0 by omega),
    he, moment_zero (s+2)] at hv
  linear_combination -hv

theorem row_gap (H : Row s h p w t) (hs : Odd s) (hz : 1 < z) (hc : z.Coprime p) :
    p^w ∣ sigma (s+2) h * gapProduct z s := by
  have h0 (i : ℕ) : K s h ((z:ZMod (p^w))^i) t = 0 := by
    rw [← Nat.cast_pow]
    exact H _ (hc.pow_left i)
  have he := isolate _ _ h0
  have eq (i : ℕ) (hi : i ∈ gaps s) :
      (z:ZMod (p^w))^(2*s+4)-(z:ZMod (p^w))^(2*s+4-i) =
        ((↑(z^(2*s+4-i)):ZMod (p^w)) * ↑(z^i-1:ℕ)) := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0 < z)), Nat.cast_one,
      Nat.cast_pow, Nat.cast_pow, mul_sub, mul_one,← pow_add,
      Nat.sub_add_cancel (gap_bounds hs hi).2]
  rw [prod_congr rfl eq,prod_mul_distrib,← Nat.cast_prod,← Nat.cast_prod,
    mul_left_comm, ← Nat.cast_mul, ← Nat.cast_mul,cast_zero_iff] at he
  have hd := Nat.Coprime.prod_right (t := gaps s)
    (s := fun i => z^(2*s+4-i)) (x := p^w) (fun _ _ => (hc.symm.pow_left _).pow_right _)
  exact hd.dvd_of_dvd_mul_left he

theorem Reduced.row_d (H : Reduced A B U a L C₀) (hp : p.Prime)
    (hl : Part p L d a₀) (h : Vanish s A B X₀ (p^w)) :
    ∃ t, t.Coprime p ∧ Row s (U*p^d) p w t := by
  have ho : (p^d).Coprime a := Nat.Coprime.of_dvd_left ⟨_,hl.eq⟩ H.la
  have hd : p ∣ a → d = 0 := by
    intro ha
    by_contra h0
    exact hp.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left (dvd_pow (dvd_refl _) h0) ho) ha
  have ht := (local_test H hp hl).mp h d ⟨le_rfl,hd⟩
  by_cases ha : p ∣ a
  · have hd' := hd ha
    refine ⟨C₀,Nat.Coprime.of_dvd_right ha H.cop,ht.row hp H.ap H.cop
      (Nat.Coprime.of_dvd_right ha H.cop) ?_⟩
    rw [hd',pow_zero,one_mul]
  · exact ⟨1,Nat.coprime_one_left _,fun _ hx => ht.K_free hp H.ap ha ho H.cop
      (Nat.coprime_one_left _) hx⟩

theorem fixed_gap (H : Reduced A B U a L C₀) (hp : p.Prime) (hs : Odd s)
    (hz : 1 < z) (hc : z.Coprime p) (h : Vanish s A B X₀ (p^w)) :
    p^w ∣ sigma (s+2) U * gapProduct z s := by
  obtain ⟨d,r,hl⟩ := exists_part hp H.lp
  obtain ⟨t,_,hr⟩ := H.row_d hp hl h
  have hd := row_gap hr hs hz hc
  by_cases hpa : p ∣ a
  · have hd0 : d = 0 := by
      by_contra h0
      have ho : (p^d).Coprime a := Nat.Coprime.of_dvd_left ⟨_,hl.eq⟩ H.la
      exact hp.coprime_iff_not_dvd.mp
        (Nat.Coprime.of_dvd_left (dvd_pow (dvd_refl _) h0) ho) hpa
    simpa only [hd0,pow_zero,mul_one] using hd
  have hu := H.fixed.coprime (hp.coprime_iff_not_dvd.mpr hpa)
  rw [sigma_mul _ (hu.pow_right _),mul_right_comm,
      ((sigma_pp_unit hp d (show 0 < s+2 by omega)).pow_left w).dvd_mul_right] at hd
  exact hd

end Detector
