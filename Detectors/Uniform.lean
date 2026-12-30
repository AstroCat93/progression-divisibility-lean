import Detectors.Lifting

/-!
# The explicit uniform bound and sharp pure-step witnesses
-/
namespace Detector
open Finset
variable {s U A a L C p v X e z n : ℕ} {B : ℤ}

def cap (p s : ℕ) : ℕ := (∑ t ∈ gaps s, eta p t) - cost p s

theorem order_prod {ι : Type*} (hp : p.Prime) (T : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ T, 0 < f i) :
    padicValNat p (∏ i ∈ T, f i) = ∑ i ∈ T, padicValNat p (f i) := by
  letI : Fact p.Prime := ⟨hp⟩
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have ht : ∀ j ∈ T, 0 < f j := fun j hj => h j (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi,padicValNat.mul (h i (mem_insert_self _ _)).ne'
      (Finset.prod_pos ht).ne',ih ht]

theorem Generator.gap_order (hz : Generator p z) (hp : p.Prime) (hs : Odd s) :
    padicValNat p (gapProduct z s) = ∑ t ∈ gaps s, eta p t := by
  rw [gapProduct,order_prod hp]
  · exact sum_congr rfl fun i hi => hz.valuation hp (gap_bounds hs hi).1
  · exact fun i hi => Nat.sub_pos_of_lt (Nat.one_lt_pow (gap_bounds hs hi).1.ne' hz.gt)

theorem full_cap (H : Reduced A B U a L C) (hp : p.Prime) (hs : Odd s)
    (hd : p^e ∣ g s A B X) :
    cost p s + e ≤ padicValNat p (sigma (s+2) U) + ∑ t ∈ gaps s, eta p t := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := generator_exists hp
  have h := g_gap H hp hs hz.gt hz.cop hd
  have h1 := sigma_pos H.up (s+2)
  have h2 := gap_pos hz.gt hs
  rwa [← order_ge hp (mul_pos h1 h2),padicValNat.mul h1.ne' h2.ne',hz.gap_order hp hs] at h

theorem cost_le_gaps (hp : p.Prime) (hs : Odd s) : cost p s ≤ ∑ t ∈ gaps s, eta p t := by
  have h := full_cap (X := 1) (e := 0) (cop_reduced (by decide : 0 < 1)
    (by decide : Nat.Coprime 1 1)) hp hs (by rw [pow_zero];exact one_dvd _)
  simpa only [show sigma (s+2) 1 = 1 by simp [sigma,ArithmeticFunction.sigma_apply],
    padicValNat.one,zero_add,add_zero] using h

theorem uniform_bound (H : Reduced A B U a L C) (hp : p.Prime) (hs : Odd s) (X : ℕ) :
    padicValNat p (g s A B X) ≤ padicValNat p (sigma (s+2) U) + cap p s := by
  have h := full_cap H hp hs ((order_ge hp (g_pos H.pos hs B X)).mp le_rfl)
  unfold cap
  omega

theorem prime_power_bound (hp : p.Prime) (hs : Odd s) (v X : ℕ) (B : ℤ) :
    padicValNat p (g s (p^v) B X) ≤ cap p s := by
  obtain ⟨V,a,L,C,H⟩ := exists_reduced (pow_pos hp.pos v) B
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp (show V ∣ p^v from ⟨_,H.step⟩)
  simpa only [padicValNat.eq_zero_of_not_dvd
    (hp.coprime_iff_not_dvd.mp (sigma_pp_unit hp i (show 0 < s+2 by omega))),zero_add] using
      uniform_bound H hp hs X

theorem coprime_bound (hp : p.Prime) (hs : Odd s) (ha : 0 < A)
    (hb : B.natAbs.Coprime A) (X : ℕ) :
    padicValNat p (g s A B X) ≤ cap p s := by
  obtain ⟨u,hu⟩ := exists_rep ha B
  have hc : u.Coprime A := by
    apply Nat.coprime_of_dvd
    intro p hp hpn hpa
    have hd := (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hpn))
    have hpb := Int.modEq_zero_iff_dvd.mp
      ((hu.symm.of_dvd (Int.natCast_dvd_natCast.mpr hpa)).trans hd)
    exact hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (Int.natCast_dvd.mp hpb) hb) hpa
  rw [← g_congr hu]
  simpa only [show sigma (s+2) 1 = 1 by simp [sigma,ArithmeticFunction.sigma_apply],
    padicValNat.one,zero_add] using uniform_bound (cop_reduced ha hc) hp hs X

/-- The table is encoded by two explicit arithmetic functions on primes. -/
def bestSix (p : ℕ) :=
  if p = 2 then 9 else if p = 3 then 3 else if p = 5 ∨ p = 7 then 1 else 0

def bestJoint (p : ℕ) := if p = 2 then 7 else bestSix p

theorem maxima_table (hp : p.Prime) :
    padicValNat p 483840 = bestSix p ∧ padicValNat p 120960 = bestJoint p := by
  by_cases h2 : p = 2
  · subst p
    rw [order_eq hp (by decide),order_eq hp (by decide)]
    decide
  by_cases h3 : p = 3
  · subst p
    rw [order_eq hp (by decide),order_eq hp (by decide)]
    decide
  by_cases h5 : p = 5
  · subst p
    rw [order_eq hp (by decide),order_eq hp (by decide)]
    decide
  by_cases h7 : p = 7
  · subst p
    rw [order_eq hp (by decide),order_eq hp (by decide)]
    decide
  have hc : p.Coprime 483840 := by
    rw [show 483840 = 2^9*(3^3*(5*7)) by decide]
    exact (((Nat.coprime_primes hp Nat.prime_two).mpr h2).pow_right _).mul_right
      ((((Nat.coprime_primes hp Nat.prime_three).mpr h3).pow_right _).mul_right
        (((Nat.coprime_primes hp (by decide : Nat.Prime 5)).mpr h5).mul_right
          ((Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr h7)))
  have hd := hp.coprime_iff_not_dvd.mp hc
  have hd' := mt (fun h : p ∣ 120960 => h.trans (by decide : 120960 ∣ 483840)) hd
  simp [bestJoint,bestSix,h2,h3,h5,h7,padicValNat.eq_zero_of_not_dvd hd,
    padicValNat.eq_zero_of_not_dvd hd']

theorem pure_maxima (hp : p.Prime) (v X : ℕ) (B : ℤ) :
    padicValNat p (G 6 (p^v) B X) ≤ bestSix p ∧ Estar p (p^v) B X ≤ bestJoint p := by
  have ha := pow_pos hp.pos v
  rw [← (maxima_table hp).1,← (maxima_table hp).2,order_ge hp (by decide),order_ge hp (by decide)]
  exact ⟨prime_power_cap hp v ((order_ge hp (g_pos ha odd_one B X)).mp le_rfl),
    prime_power_joint_cap hp v ((order_ge hp (joint_pos ha B X)).mp le_rfl)⟩

theorem pure_attains (hp : p.Prime) :
    ∃ v C : ℕ, 0 < v ∧ C.Coprime p ∧ ∀ X : ℕ,
      padicValNat p (G 6 (p^v) C X) = bestSix p ∧
      Estar p (p^v) C X = bestJoint p := by
  suffices ∃ v C : ℕ, 0 < v ∧ C.Coprime p ∧ ∀ X : ℕ,
      p^(bestSix p) ∣ g 1 (p^v) C X ∧ p^(bestJoint p) ∣ joint (p^v) C X by
    obtain ⟨v,C,hv,hc,hl⟩ := this
    refine ⟨v,C,hv,hc,fun X => ?_⟩
    have ⟨l,r⟩ := hl X
    have ⟨u,u'⟩ := pure_maxima hp v X C
    exact ⟨le_antisymm u ((order_ge hp (g_pos (pow_pos hp.pos _) odd_one _ _)).mpr l),
      le_antisymm u' ((order_ge hp (joint_pos (pow_pos hp.pos _) _ _)).mpr r)⟩
  by_cases h2 : p = 2
  · subst p
    have H : Tests 1 1 (2^4) 1 7 (2^10) :=
      sharp_raw (dvd_refl 16) (Nat.ModEq.refl 7) pair_sharp_two (by decide)
    exact ⟨4,7,by decide,by decide,sharp_lower Nat.prime_two (by decide) (by decide) (by decide) H
      (by rw [cost_two_first];decide) (by rw [cost_two (by decide)];decide)⟩
  by_cases h3 : p = 3
  · subst p
    have H : Tests 1 1 (3^2) 1 2 (3^4) :=
      sharp_raw (dvd_refl 9) (Nat.ModEq.refl 2) pair_sharp_three (by decide)
    exact ⟨2,2,by decide,by decide,sharp_lower hp (by decide) (by decide) (by decide) H
      (by rw [cost_three];decide) (by rw [cost_three];decide)⟩
  by_cases h5 : p = 5
  · subst p
    have H : Tests 1 1 (5^1) 1 2 (5^1) :=
      sharp_raw (dvd_refl 5) (Nat.ModEq.refl 2) pair_sharp_five (by decide)
    exact ⟨1,2,by decide,by decide,sharp_lower hp (by decide) (by decide) (by decide) H
      (by rw [cost_large hp (by decide)];decide) (by rw [cost_large hp (by decide)];decide)⟩
  by_cases h7 : p = 7
  · subst p
    have H : Tests 1 1 (7^1) 1 3 (7^1) :=
      sharp_raw (dvd_refl 7) (Nat.ModEq.refl 3) pair_sharp_seven (by decide)
    exact ⟨1,3,by decide,by decide,sharp_lower hp (by decide) (by decide) (by decide) H
      (by rw [cost_large hp (by decide)];decide) (by rw [cost_large hp (by decide)];decide)⟩
  exact ⟨1,1,by decide,Nat.coprime_one_left p,fun _ => by simp [bestSix,bestJoint,h2,h3,h5,h7]⟩

theorem reduced_maxima (hp : p.Prime) (ha : 0 < A) (hb : B.natAbs.Coprime A)
    (X : ℕ) : padicValNat p (G 6 A B X) ≤ bestSix p ∧ Estar p A B X ≤ bestJoint p := by
  obtain ⟨l,r⟩ := maximum_reduced ha hb X
  rw [← (maxima_table hp).1,← (maxima_table hp).2,order_ge hp (by decide),order_ge hp (by decide)]
  exact ⟨((order_ge hp (g_pos ha odd_one B X)).mp le_rfl).trans l,
    ((order_ge hp (joint_pos ha B X)).mp le_rfl).trans r⟩

theorem reduced_attains (hp : p.Prime) (X : ℕ) :
    Nat.Coprime 4007 5040 ∧ padicValNat p (G 6 5040 4007 X) = bestSix p ∧
      Estar p 5040 4007 X = bestJoint p := by
  rw [Estar,(sharp5040 X).1,(sharp5040 X).2]
  exact ⟨by decide,maxima_table hp⟩

end Detector
