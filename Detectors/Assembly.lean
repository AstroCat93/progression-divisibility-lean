import Detectors.Peeling
import Detectors.Uniform

/-!
# The exact tail formula

Only the prime factors of 6a need local lists. The common factor at every
other prime is treated in one step.
-/
namespace Detector
open Finset
variable {A a C U L p z f d w s X e n m : ℕ} {B : ℤ} {Z : ℕ → ℕ}

def assemble (a n : ℕ) (F : ℕ → ℕ) :=
  away (6*a) n * ∏ p ∈ (6*a).primeFactors, p^(F p)

theorem eq_pp (H : ∀ p e : ℕ, p.Prime → (p^e ∣ m ↔ p^e ∣ n)) : m = n := by
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd];exact fun p e hp => (H p e hp).mp
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd];exact fun p e hp => (H p e hp).mpr

theorem external_case (hp : p.Prime) (hd : ¬p ∣ 6*a) : 5 ≤ p ∧ ¬p ∣ a := by
  have hn : ¬p ∣ 6 := fun h => hd (dvd_mul_of_dvd_left h _)
  refine ⟨?_,fun h => hd (dvd_mul_of_dvd_right h _)⟩
  by_contra! h
  have h' := hp.two_le
  interval_cases p <;> first | exact hn (by decide) | exact (by decide : ¬ Nat.Prime 4) hp

theorem assembled_eq (F : ℕ → ℕ) (ha : 0 < a) (hn : 0 < n) (hm : 0 < m)
    (inside : ∀ p : ℕ, p.Prime → p ∣ 6*a → padicValNat p m = F p)
    (outside : ∀ p e : ℕ, p.Prime → 5 ≤ p → ¬ p ∣ a → (p^e ∣ m ↔ p^e ∣ n)) :
    m = assemble a n F := by
  apply eq_pp
  intro p e hp
  have h6 : 6*a ≠ 0 := by positivity
  unfold assemble
  by_cases hd : p ∣ 6*a
  · have ht := Nat.mem_primeFactors.mpr ⟨hp,hd,h6⟩
    have hc : p.Coprime (away (6*a) n) := (Nat.Coprime.of_dvd_right hd (away_unit hn)).symm
    have hR : p.Coprime (∏ q ∈ (6*a).primeFactors.erase p, q^(F q)) := by
      apply Nat.Coprime.prod_right
      intro q hq
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      exact ((Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors hq)).mpr hne.symm).pow_right _
    rw [← Finset.prod_erase_mul _ (fun q => q^(F q)) ht,
      (hc.pow_left e).dvd_mul_left,(hR.pow_left e).dvd_mul_left,
      Nat.pow_dvd_pow_iff_le_right hp.one_lt,← inside p hp hd,order_ge hp hm]
  · have hc : p.Coprime (∏ q ∈ (6*a).primeFactors, q^(F q)) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : p ≠ q := by rintro rfl;exact hd (Nat.mem_primeFactors.mp hq).2.1
      exact ((Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow_right _
    rw [(hc.pow_left e).dvd_mul_right,away_iff hp hd hn]
    exact outside p e hp (external_case hp hd).1 (external_case hp hd).2

def Supplies (a : ℕ) (Z : ℕ → ℕ) := ∀ p : ℕ, p.Prime → p ∣ 6*a → Generator p (Z p)

def localExp (U a L C : ℕ) (Z : ℕ → ℕ) (s p : ℕ) :=
  padicValNat p (localG (makeSlots U a L C p (Z p)) p s)

def localStar (U a L C : ℕ) (Z : ℕ → ℕ) (p : ℕ) :=
  padicValNat p (localJoint (makeSlots U a L C p (Z p)) p)

/-- Theorem 1, individual formula. -/
theorem g_formula (H : Reduced A B U a L C) (hZ : Supplies a Z) (hs : Odd s) (X : ℕ) :
    g s A B X = assemble a (gamma s U L) (localExp U a L C Z s) := by
  have hg := Nat.pos_of_dvd_of_pos (dvd_gamma.mp (dvd_refl (gamma s U L))).1
    (sigma_pos H.up s)
  exact assembled_eq _ H.ap hg (g_pos H.pos hs B X)
    (fun p hp hd => (list_order H hp (hZ p hp hd) hs X).2)
    (fun _ _ hp h5 ha => g_external H hp h5 ha hs)

/-- Theorem 1, simultaneous formula. -/
theorem joint_formula (H : Reduced A B U a L C) (hZ : Supplies a Z) (X : ℕ) :
    joint A B X = assemble a (gammaStar U) (localStar U a L C Z) := by
  have hg := Nat.pos_of_dvd_of_pos (gammaStar_iff.mp (dvd_refl (gammaStar U)) 1 odd_one)
    (sigma_pos H.up 1)
  exact assembled_eq _ H.ap hg (joint_pos H.pos B X)
    (fun p hp hd => (list_joint_order H hp (hZ p hp hd) X).2)
    (fun _ _ hp h5 ha => joint_external H hp h5 ha)

end Detector
