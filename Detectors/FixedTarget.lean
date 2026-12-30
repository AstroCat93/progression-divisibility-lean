import Detectors.NonunitTwo

/-!
# A uniform finite weight list when the target divisor is fixed

This concerns a fixed M. Recovering the exact simultaneous gcd uniformly
in the progression is a different question.
-/
namespace Detector
open Finset
variable {Q p e t i s A M X n : ℕ} {B : ℤ}

def maxPower (Q : ℕ) := Q.primeFactors.sup fun p => padicValNat p Q

theorem le_maxPower (hq : 0 < Q) (hp : p.Prime) (hd : p^e ∣ Q) : e ≤ maxPower Q := by
  by_cases h : e = 0
  · rw [h];exact Nat.zero_le _
  have hh := Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow (dvd_refl _) h).trans hd,hq.ne'⟩
  exact ((order_ge hp hq).mpr hd).trans (le_sup (f := fun p => padicValNat p Q) hh)

theorem maxPower_three (hm : 0 < M) : 3 ≤ maxPower (24*M) :=
  le_maxPower (by omega) Nat.prime_two (dvd_mul_of_dvd_left (by decide : 2^3 ∣ 24) _)

theorem power_period (hp : p.Prime) (hd : p^e ∣ Q) (ht : e ≤ t) (i d : ℕ) :
    (d:ZMod (p^e))^(t+Q.totient*i) = (d:ZMod (p^e))^t := by
  rw [pow_add,pow_mul]
  by_cases h : p ∣ d
  · have he : (d:ZMod (p^e))^t = 0 := by
      rw [← Nat.cast_pow,cast_zero_iff]
      exact (pow_dvd_pow p ht).trans (pow_dvd_pow_of_dvd h t)
    rw [he,zero_mul]
  have h1 := Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right e)
  obtain ⟨j,hj⟩ := Nat.totient_dvd_of_dvd hd
  have hh : (d:ZMod (p^e))^(p^e).totient = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_one (R := ZMod (p^e)),ZMod.natCast_eq_natCast_iff]
    exact h1
  rw [hj,pow_mul,hh,one_pow,one_pow,mul_one]

theorem num_period (hq : 0 < Q) (ht : maxPower Q ≤ t)
    (h : Q ∣ num t n) (i : ℕ) : Q ∣ num (t+Q.totient*i) n := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  have he := (le_maxPower hq hp hd).trans ht
  have hh : (num (t+Q.totient*i) n:ZMod (p^e)) = num t n := by
    simp only [num,Nat.cast_sum]
    apply sum_congr rfl
    intro z hz
    rw [cast_phi _ hz,cast_phi _ hz,power_period hp hd he]
  rw [← cast_zero_iff,hh,cast_zero_iff]
  exact hd.trans h

theorem period_index (hm : 0 < M) (hs : Odd s) (hl : 3 ≤ s) :
    ∃ t i, Odd t ∧ 3 ≤ t ∧ t < maxPower (24*M)+(24*M).totient ∧
      (s = t ∨ maxPower (24*M) ≤ t ∧ s = t+(24*M).totient*i) := by
  let w := maxPower (24*M)
  let d := (24*M).totient
  have hd : 0 < d := Nat.totient_pos.mpr (by omega)
  by_cases h : s < w
  · exact ⟨s,0,hs,hl,lt_of_lt_of_le h (Nat.le_add_right _ _),.inl rfl⟩
  let i := (s-w)/d
  let t := w+(s-w)%d
  have hw : w ≤ t := Nat.le_add_right _ _
  have he : s = t+d*i := by
    have := Nat.mod_add_div (s-w) d
    unfold t i
    omega
  have ht : Odd t := by
    have he' : Even (d*i) := (Nat.totient_even (show 2 < 24*M by omega)).mul_right _
    rw [Nat.even_iff] at he'
    rw [Nat.odd_iff] at hs ⊢
    omega
  exact ⟨t,i,ht,(maxPower_three hm).trans hw,Nat.add_lt_add_left (Nat.mod_lt _ hd) _,
    .inr ⟨hw,he⟩⟩

def targetWeights (M : ℕ) :=
  insert 6 (((Ico 3 (maxPower (24*M)+(24*M).totient)).filter (fun t => Odd t)).image
    (fun t => t+5))

theorem fixed_target (ha : 0 < A) (hm : 0 < M) (B : ℤ) (X : ℕ) :
    M ∣ joint A B X ↔ ∀ k ∈ targetWeights M, M ∣ G k A B X := by
  rw [dvd_joint_iff ha]
  constructor
  · intro h k hk
    rw [targetWeights,mem_insert] at hk
    rcases hk with rfl|hk
    · exact h _ odd_one
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
    rw [G,Nat.add_sub_cancel]
    exact h t (mem_filter.mp ht).2
  intro h s hs
  by_cases h1 : s = 1
  · subst s;exact h 6 (mem_insert_self _ _)
  have hl : 3 ≤ s := by obtain ⟨j,hj⟩ := hs;omega
  obtain ⟨t,i,ht,ht',hh,he⟩ := period_index hm hs hl
  have hmem : t+5 ∈ targetWeights M := mem_insert_of_mem
    (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_Ico.mpr ⟨ht',hh⟩,ht⟩,rfl⟩)
  have hd := h _ hmem
  rw [G,Nat.add_sub_cancel,dvd_g_iff ha ht] at hd
  rw [dvd_g_iff ha hs]
  intro n hn
  have h0 := (dvd_b ht n M).mp (hd n hn)
  rw [den,if_neg (by omega : t ≠ 1)] at h0
  rw [dvd_b hs,den,if_neg h1]
  rcases he with rfl | ⟨hw,rfl⟩
  · exact h0
  exact num_period (by omega) hw h0 i

end Detector
