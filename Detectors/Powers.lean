import Detectors.PowerFactors

/-!
# Theorem 7, exact powers of two

The result is an equivalence. It does not decide either infinitude question.
-/
namespace Detector
open Finset

def specialPrimes : Set ℕ :=
  {q | Nat.Prime q ∧ ∃ m : ℕ, 2 ≤ m ∧ (q+1 = 2^m ∨ q+1 = 3*2^m)}

def ArbitraryExactPowers : Prop :=
  ∀ k : ℕ, ∃ a : ℕ, k < a ∧ ∃ A : ℕ, 0 < A ∧ ∃ B : ℤ, joint A B 1 = 2^a

variable {n r j a : ℕ}

theorem special_or_small (hr : r.Prime) (hd : r+1 ∣ 24*2^a) :
    r ∈ specialPrimes ∨ r ≤ 5 := by
  rw [show 24 = 3*2^3 by decide,mul_assoc,← pow_add] at hd
  by_cases h3 : 3 ∣ r+1
  · obtain ⟨k,hk⟩ := h3
    rw [hk,Nat.mul_dvd_mul_iff_left (by decide)] at hd
    obtain ⟨m,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    by_cases h : 2 ≤ m
    · exact .inl ⟨hr,m,h,.inr hk⟩
    · right
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ 1 by omega)
      omega
  · have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hc.dvd_of_dvd_mul_left hd)
    by_cases h : 2 ≤ m
    · exact .inl ⟨hr,m,h,.inl hm⟩
    · right
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ 1 by omega)
      omega

theorem power_budget (T : Finset ℕ) (hT : ∀ p, p ∈ specialPrimes ∨ p ≤ 5 → p ∈ T)
    (hn : 0 < n) (h : Compatible n a) :
    padicValNat 2 (sigma 3 n) ≤
      ∑ r ∈ n.primeFactors ∩ T, padicValNat 2 (r+1) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | h0 => omega
  | h1 => simp [sigma,ArithmeticFunction.sigma_apply]
  | hp p j hp hj =>
    by_cases h2 : p = 2
    · subst p
      have hu := sigma_pp_unit hp j (by decide : 0 < 3)
      rw [padicValNat.eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hu)]
      exact Nat.zero_le _
    have ho := hp.odd_of_ne_two h2
    rcases Nat.even_or_odd j with he | he
    · rw [even_three_order hp ho he]
      exact Nat.zero_le _
    have h1 : j%4 = 1 := by
      have hf := no_fourth hp ho h
      obtain ⟨i,hi⟩ := he
      omega
    have hd := h _ (fun _ hs => odd_input_factor hp he hs)
    have hm := hT p (special_or_small hp hd)
    rw [odd_three_order hp ho h1,Nat.primeFactors_prime_pow hj.ne' hp,
      Finset.singleton_inter_of_mem hm,Finset.sum_singleton]
  | h x y hx hy hc ihx ihy =>
    have hx0 : 0 < x := by omega
    have hy0 : 0 < y := by omega
    have hd := hc.disjoint_primeFactors
    have hd' : Disjoint (x.primeFactors ∩ T) (y.primeFactors ∩ T) :=
      hd.mono (inter_subset_left) (inter_subset_left)
    rw [sigma_mul _ hc,padicValNat.mul (sigma_pos hx0 _).ne' (sigma_pos hy0 _).ne',
      Nat.primeFactors_mul hx0.ne' hy0.ne',union_inter_distrib_right,sum_union hd']
    exact Nat.add_le_add (ihx hx0 (h.left hc)) (ihy hy0 (h.right hc))

theorem exact_bound (T : Finset ℕ) (hT : ∀ p, p ∈ specialPrimes ∨ p ≤ 5 → p ∈ T)
    {A : ℕ} {B : ℤ} (hA : 0 < A) (he : joint A B 1 = 2^a) :
    a ≤ 9 + ∑ r ∈ T, padicValNat 2 (r+1) := by
  obtain ⟨U,d,L,C,H⟩ := exists_reduced hA B
  have hb := power_budget T hT H.up (H.compatible he)
  have hle := hb.trans (Finset.sum_le_sum_of_subset (Finset.inter_subset_right))
  have hd := (joint_dvd_g (B := B) (X := 1) hA odd_one).trans (first_uniform H 1)
  rw [he] at hd
  have hs := sigma_pos H.up 3
  have ha := (order_ge Nat.prime_two (mul_pos hs (by decide : 0 < 483840))).mpr hd
  rw [padicValNat.mul hs.ne' (by decide),
    show padicValNat 2 483840 = 9 from (order_eq Nat.prime_two (by decide)).mpr (by decide)] at ha
  omega

theorem special_necessary (h : ArbitraryExactPowers) : specialPrimes.Infinite := by
  intro hf
  let T := hf.toFinset ∪ range 6
  have hT : ∀ p, p ∈ specialPrimes ∨ p ≤ 5 → p ∈ T := by
    intro p hp
    exact mem_union.mpr (hp.imp (fun h => hf.mem_toFinset.mpr h) (fun h => mem_range.mpr (by omega)))
  obtain ⟨a,ha,A,hA,B,hB⟩ := h (9 + ∑ r ∈ T, padicValNat 2 (r+1))
  exact (not_le_of_gt ha) (exact_bound T hT hA hB)

theorem special_sufficient (h : specialPrimes.Infinite) : ArbitraryExactPowers := by
  intro k
  obtain ⟨q,⟨hq,m,hm,hf⟩,hl⟩ := h.exists_gt (3*2^(k+2))
  have hm' : k < m-2 := by
    by_contra hn
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ k+2 by omega)
    omega
  have ho := hq.odd_of_ne_two (show q ≠ 2 by have := Nat.pow_pos (by decide : 0 < 2) (n:=k+2);omega)
  refine ⟨m-2,hm',q^2,pow_pos hq.pos _,((2*q:ℕ):ℤ),?_⟩
  rw [line_formula hq ho]
  have hf' : q+1 = 4*2^(m-2) ∨ q+1 = 12*2^(m-2) := by
    rw [show 2^m = 4*2^(m-2) from by rw [show 4 = 2^2 by decide,←pow_add,show 2+(m-2)=m by omega]] at hf
    omega
  have hq8 : ¬ q ≡ 1 [MOD 8] := by
    unfold Nat.ModEq
    omega
  rw [if_neg hq8,pow_zero,mul_one]
  rcases hf' with hf | hf
  · have hc : Nat.gcd (2^(m-2)) 3 = 1 := (show Nat.Coprime 2 3 by decide).pow_left _
    rw [hf,show 12 = 4*3 by decide,Nat.gcd_mul_left,hc,mul_one,Nat.mul_div_cancel_left _ (by decide)]
  · rw [hf,Nat.gcd_eq_right (dvd_mul_right 12 _),Nat.mul_div_cancel_left _ (by decide)]

theorem powers_iff : ArbitraryExactPowers ↔ specialPrimes.Infinite :=
  ⟨special_necessary,special_sufficient⟩

end Detector
