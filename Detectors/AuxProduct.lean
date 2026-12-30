import Detectors.SelectPrimes

/-!
# Controlling the other factors of a divisor sum
-/
namespace Detector
open Finset

variable {p q k j v n h e : ℕ} {S T : Finset ℕ} {Q : ℕ → ℕ}

def Separators (S : Finset ℕ) (Q : ℕ → ℕ) := ∀ p ∈ S, Separator S p (Q p)

theorem Panel.choose (H : Panel k S) : ∃ Q, Separators S Q := by
  have h (p : ℕ) : ∃ q, p ∈ S → Separator S p q := by
    by_cases hp : p ∈ S
    · obtain ⟨q,hq⟩ := H.separator hp
      exact ⟨q,fun _ => hq⟩
    · exact ⟨0,fun hm => (hp hm).elim⟩
  let Q := fun p => Classical.choose (h p)
  exact ⟨Q,fun p hp => Classical.choose_spec (h p) hp⟩

def block (Q : ℕ → ℕ) (p : ℕ) := (Q p)^(halfOrder p-1)

def commonCore (Q : ℕ → ℕ) (S : Finset ℕ) := ∏ p ∈ S, block Q p

theorem Separators.pos (G : Separators S Q) (h : T ⊆ S) :
    0 < commonCore Q T :=
  prod_pos fun _ hp => pow_pos (G _ (h hp)).prime.pos _

theorem Separators.unit (G : Separators S Q) (hp : p ∈ S) :
    p.Coprime (commonCore Q S) :=
  Nat.Coprime.prod_right fun _ hq => ((G _ hq).at_all hp).symm.pow_right _

theorem Separators.isolate (G : Separators S Q) (H : Panel k S) (hp : p ∈ S)
    (h : T ⊆ S) (ht : p ∉ T) :
    (block Q p).Coprime (commonCore Q T) := by
  apply Nat.Coprime.prod_right
  intro r hr
  have hs := h hr
  have hn : p ≠ r := by rintro rfl;exact ht hr
  have he := Separator.neq (H.good p hp) hp (G _ hp) (G _ hs) hn
  exact (((Nat.coprime_primes (G p hp).prime (G r hs).prime).mpr he).pow_left _).pow_right _

theorem alternating_sigma (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (he : (q:ZMod p) = -1) (hj : Odd j) (hh : Odd h) :
    (sigma j (q^(h-1)):ZMod p) = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hh' : Even (h-1) := by
    obtain ⟨t,ht⟩ := hh
    exact ⟨t,by omega⟩
  have ht := sigma_geom (R := ZMod p) hq j (h-1)
  rw [he,hj.neg_pow,one_pow,hh'.neg_pow,one_pow,one_pow,mul_one] at ht
  have h2 : (1:ZMod p) - -1 ≠ 0 := by
    rw [sub_neg_eq_add,one_add_one_eq_two]
    simpa only [Nat.cast_ofNat,one_add_one_eq_two] using
      ((ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr ho)).ne_zero
  exact mul_left_cancel₀ h2 (ht.trans (mul_one _).symm)

theorem Separators.sigma_rest (G : Separators S Q) (H : Panel k S) (hp : p ∈ S)
    (ht : T ⊆ S) (hn : p ∉ T) (hj : Odd j) :
    (sigma j (commonCore Q T) : ZMod p) = 1 := by
  induction T using Finset.induction_on with
  | empty => simp [commonCore,sigma,ArithmeticFunction.sigma_apply]
  | @insert r T hr ih =>
    have hr' := ht (mem_insert_self _ _)
    have ht' : T ⊆ S := (subset_insert _ _).trans ht
    obtain ⟨hn',hn⟩ := not_or.mp (mt mem_insert.mpr hn)
    have he : commonCore Q (insert r T) = block Q r * commonCore Q T := prod_insert hr
    rw [he,sigma_mul _ (G.isolate H hr' ht' hr),Nat.cast_mul,ih ht' hn,mul_one]
    exact alternating_sigma (H.good _ hp).prime (H.good _ hp).odd (G r hr').prime
      ((G r hr').other p hp hn') hj (H.good _ hr').half.2

theorem Separators.sigma_eq (G : Separators S Q) (H : Panel k S) (hp : p ∈ S)
    (hj : Odd j) :
    (sigma j (commonCore Q S) : ZMod p) = (sigma j (block Q p):ZMod p) := by
  have hd := G.isolate H hp (erase_subset p S) (not_mem_erase _ _)
  have he : block Q p * commonCore Q (S.erase p) = commonCore Q S := mul_prod_erase _ _ hp
  rw [← he,sigma_mul _ hd,Nat.cast_mul,
    G.sigma_rest H hp (erase_subset p S) (not_mem_erase _ _) hj,mul_one]

theorem Separators.sigma_val (G : Separators S Q) (H : Panel k S) (hp : p ∈ S)
    (hj : Odd j) :
    padicValNat p (sigma j (commonCore Q S)) = padicValNat p (sigma j (block Q p)) := by
  letI : Fact p.Prime := ⟨(H.good _ hp).prime⟩
  have hd := G.isolate H hp (erase_subset p S) (not_mem_erase _ _)
  have he : block Q p * commonCore Q (S.erase p) = commonCore Q S := mul_prod_erase _ _ hp
  have hu := G.sigma_rest H hp (erase_subset p S) (not_mem_erase _ _) hj
  have hv : ¬p ∣ sigma j (commonCore Q (S.erase p)) := by
    rw [← cast_zero_iff,hu];exact one_ne_zero
  have hh : 0 < block Q p := pow_pos (G p hp).prime.pos _
  rw [← he,sigma_mul _ hd,padicValNat.mul (sigma_pos hh _).ne'
    (sigma_pos (G.pos (erase_subset _ _)) _).ne',padicValNat.eq_zero_of_not_dvd hv,add_zero]

end Detector
