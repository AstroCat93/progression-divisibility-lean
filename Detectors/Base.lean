import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Lattice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Prime-detecting coefficients, arithmetic progressions, and infinite gcds

The public weight is k. Internally we use the positive odd exponent s = k - 5.
All sums below are over ordered positive factor pairs. The shift is an integer.
The cutoff can be zero because membership also requires a positive index.
-/

namespace Detector
open Finset

/-- Normalizing divisor in the displayed family. -/
def den (s : ℕ) : ℕ := if s = 1 then 6 else 24

/-- Ordered divisor-pair summand. -/
def phi (s d e : ℕ) : ℕ := d ^ s * (d ^ 2 - 1) * (e ^ 2 - 1)

/-- The unnormalized coefficient from equation (2). -/
def num (s n : ℕ) : ℕ := ∑ z ∈ n.divisorsAntidiagonal, phi s z.1 z.2

/-- Coefficient indexed by the internal exponent. -/
def b (s n : ℕ) : ℕ := num s n / den s

/-- Coefficient indexed by the weight. Only even k ≥ 6 enter the statements. -/
def coefficient (k n : ℕ) : ℕ := b (k - 5) n

def Tail (A : ℕ) (B : ℤ) (X n : ℕ) : Prop :=
  0 < n ∧ X ≤ n ∧ (n : ℤ) ≡ B [ZMOD (A : ℤ)]

/-- Numerical supremum of common divisors. Unbounded sets have supremum 0 in ℕ. -/
noncomputable def gcdSet (T : Set ℕ) : ℕ :=
  sSup {d : ℕ | ∀ z ∈ T, d ∣ z}

noncomputable def g (s A : ℕ) (B : ℤ) (X : ℕ := 1) : ℕ :=
  gcdSet {z | ∃ n, Tail A B X n ∧ z = b s n}

noncomputable def G (k A : ℕ) (B : ℤ) (X : ℕ := 1) : ℕ :=
  g (k - 5) A B X

noncomputable def joint (A : ℕ) (B : ℤ) (X : ℕ := 1) : ℕ :=
  gcdSet {z | ∃ s, Odd s ∧ z = g s A B X}

theorem den_pos (s : ℕ) : 0 < den s := by unfold den; split <;> decide

theorem den_dvd_24 (s : ℕ) : den s ∣ 24 := by unfold den; split <;> decide

theorem cast_zero_iff (m n : ℕ) : (n : ZMod m) = 0 ↔ m ∣ n := by
  simpa only [Nat.cast_zero] using
    ((ZMod.natCast_eq_natCast_iff n 0 m).trans Nat.modEq_zero_iff_dvd)

theorem den_dvd_first {s : ℕ} (hs : Odd s) (d : ℕ) :
    den s ∣ d ^ s * (d ^ 2 - 1) := by
  have h1 : 0 < s := hs.pos
  obtain rfl | hd := Nat.eq_zero_or_pos d
  · simp [zero_pow h1.ne']
  have hd' : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ hd
  by_cases h : s = 1
  · subst s
    rw [show den 1 = 6 by rfl, ← cast_zero_iff, Nat.cast_mul, Nat.cast_sub hd',
      Nat.cast_one, Nat.cast_pow, Nat.cast_pow]
    exact (show ∀ x : ZMod 6, x ^ 1 * (x ^ 2 - 1) = 0 by decide) d
  · have h3 : 3 ≤ s := by obtain ⟨m, hm⟩ := hs; omega
    rw [show den s = 24 from if_neg h, ← cast_zero_iff, Nat.cast_mul, Nat.cast_sub hd',
      Nat.cast_one, Nat.cast_pow, Nat.cast_pow]
    have hz := (show ∀ x : ZMod 24, x ^ 3 * (x ^ 2 - 1) = 0 by decide) d
    rw [show s = (s - 3) + 3 by omega, pow_add, mul_assoc, hz, mul_zero]

theorem den_dvd_num {s : ℕ} (hs : Odd s) (n : ℕ) : den s ∣ num s n :=
  Finset.dvd_sum fun z _ => dvd_mul_of_dvd_left (den_dvd_first hs z.1) _

theorem den_mul_b {s : ℕ} (hs : Odd s) (n : ℕ) : den s * b s n = num s n :=
  Nat.mul_div_cancel' (den_dvd_num hs n)

theorem dvd_b {s : ℕ} (hs : Odd s) (n M : ℕ) :
    M ∣ b s n ↔ den s * M ∣ num s n := by
  rw [← den_mul_b hs, Nat.mul_dvd_mul_iff_left (den_pos _)]

theorem b_pos_mul {s : ℕ} (hs : Odd s) {d e : ℕ} (hd : 1 < d) (he : 1 < e) :
    0 < b s (d * e) := by
  have hn : 0 < num s (d * e) := by
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨(d,e), Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by positivity⟩, ?_⟩
    have h2 : 0 < d ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
    have h3 : 0 < e ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
    change 0 < d ^ s * (d ^ 2 - 1) * (e ^ 2 - 1)
    positivity
  exact Nat.div_pos (Nat.le_of_dvd hn (den_dvd_num hs _)) (den_pos _)

theorem b_zero_iff_prime {s n : ℕ} (hs : Odd s) (hn : 2 ≤ n) :
    b s n = 0 ↔ Nat.Prime n := by
  constructor
  · intro hz
    refine Nat.prime_def.mpr ⟨hn, ?_⟩
    rintro m ⟨k, rfl⟩
    by_cases h : m = 1
    · exact Or.inl h
    by_cases h' : k = 1
    · simp [h']
    have hm : 1 < m := by
      have : m ≠ 0 := by intro H; simp [H] at hn
      omega
    have hk : 1 < k := by
      have : k ≠ 0 := by intro H; simp [H] at hn
      omega
    exact ((b_pos_mul hs hm hk).ne' hz).elim
  · intro hp
    suffices num s n = 0 by simp [b, this]
    apply sum_eq_zero
    rintro ⟨d,e⟩ h
    have he : d * e = n := (Nat.mem_divisorsAntidiagonal.mp h).1
    rcases hp.eq_one_or_self_of_dvd d ⟨e,he.symm⟩ with hd | hd
    · simp [phi, hd]
    · have hn' : e = 1 := by
        rw [hd] at he
        exact Nat.eq_of_mul_eq_mul_left hp.pos (he.trans (Nat.mul_one n).symm)
      simp [phi, hn']

theorem gcdSet_spec {T : Set ℕ} (h : ∃ z ∈ T, 0 < z) (a : ℕ) :
    a ∣ gcdSet T ↔ ∀ z ∈ T, a ∣ z := by
  let S := {d : ℕ | ∀ z ∈ T, d ∣ z}
  obtain ⟨z, hz, hp⟩ := h
  have hb : BddAbove S := ⟨z, fun _ hd => Nat.le_of_dvd hp (hd z hz)⟩
  have hg : gcdSet T ∈ S := Nat.sSup_mem ⟨1, fun _ _ => one_dvd _⟩ hb
  constructor
  · exact fun ha n htn => ha.trans (hg n htn)
  · intro ha
    have hm : Nat.lcm (gcdSet T) a ∈ S := fun n htn => Nat.lcm_dvd (hg n htn) (ha n htn)
    have hle : Nat.lcm (gcdSet T) a ≤ gcdSet T := le_csSup hb hm
    have hpos : 0 < gcdSet T := le_csSup hb (show 1 ∈ S from fun _ _ => one_dvd _)
    have ha' := Nat.pos_of_dvd_of_pos (ha z hz) hp
    have he := le_antisymm hle
      (Nat.le_of_dvd (Nat.lcm_pos hpos ha') (Nat.dvd_lcm_left _ _))
    exact (Nat.dvd_lcm_right (gcdSet T) a).trans (dvd_of_eq he)

variable {A s X Y n m p : ℕ} {B : ℤ}

theorem Tail.ofNat {C : ℕ} :
    Tail A C X n ↔ 0 < n ∧ X ≤ n ∧ n ≡ C [MOD A] := by
  simp only [Tail, Int.natCast_modEq_iff]

theorem tail_congr {C : ℤ} (hc : B ≡ C [ZMOD (A : ℤ)]) :
    Tail A B X n ↔ Tail A C X n :=
  ⟨fun ⟨hn,hx,h⟩ => ⟨hn,hx,h.trans hc⟩, fun ⟨hn,hx,h⟩ => ⟨hn,hx,h.trans hc.symm⟩⟩

theorem exists_rep (hA : 0 < A) (B : ℤ) : ∃ C : ℕ, (C : ℤ) ≡ B [ZMOD (A : ℤ)] := by
  refine ⟨(B % A).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact Int.mod_modEq _ _

theorem tail_factor (hA : 0 < A) (B : ℤ) (X : ℕ) :
    ∃ d e, 1 < d ∧ 1 < e ∧ Tail A B X (d * e) := by
  obtain ⟨C,hc⟩ := exists_rep hA B
  have h1 : A+1 ≡ 1 [MOD A] := by simp [Nat.ModEq, Nat.add_mod]
  have h2 : A*(X+2)+C ≡ C [MOD A] := by simp [Nat.ModEq, Nat.add_mod]
  have h3 : X+2 ≤ A*(X+2)+C := by nlinarith
  refine ⟨A+1, A*(X+2)+C, by omega, by omega, (tail_congr hc).mp (Tail.ofNat.mpr ?_)⟩
  refine ⟨by positivity, ?_, ?_⟩
  · nlinarith
  · simpa only [one_mul] using h1.mul h2

theorem g_has_pos (hA : 0 < A) (hs : Odd s) (B : ℤ) (X : ℕ) :
    ∃ z ∈ {z | ∃ n, Tail A B X n ∧ z = b s n}, 0 < z := by
  obtain ⟨d,e,hd,he,h⟩ := tail_factor hA B X
  exact ⟨_, ⟨_, h, rfl⟩, b_pos_mul hs hd he⟩

theorem dvd_g_iff (hA : 0 < A) (hs : Odd s) :
    m ∣ g s A B X ↔ ∀ n, Tail A B X n → m ∣ b s n := by
  rw [g, gcdSet_spec (g_has_pos hA hs B X)]
  exact ⟨fun h n hn => h _ ⟨n, hn, rfl⟩, by rintro h _ ⟨n,hn,rfl⟩; exact h n hn⟩

theorem g_pos (hA : 0 < A) (hs : Odd s) (B : ℤ) (X : ℕ) :
    0 < g s A B X := by
  obtain ⟨d,e,hd,he,h⟩ := tail_factor hA B X
  exact Nat.pos_of_dvd_of_pos ((dvd_g_iff hA hs).mp (dvd_refl _) _ h) (b_pos_mul hs hd he)

theorem dvd_joint_iff (hA : 0 < A) :
    m ∣ joint A B X ↔ ∀ s, Odd s → m ∣ g s A B X := by
  have h : ∃ z ∈ {z | ∃ s, Odd s ∧ z = g s A B X}, 0 < z :=
    ⟨_, ⟨1, odd_one, rfl⟩, g_pos hA odd_one B X⟩
  rw [joint, gcdSet_spec h]
  exact ⟨fun H s hs => H _ ⟨s, hs, rfl⟩, by rintro H _ ⟨s, hs, rfl⟩; exact H s hs⟩

theorem joint_dvd_g (hA : 0 < A) (hs : Odd s) : joint A B X ∣ g s A B X :=
  (dvd_joint_iff hA).mp (dvd_refl _) _ hs

theorem joint_pos (hA : 0 < A) (B : ℤ) (X : ℕ) : 0 < joint A B X :=
  Nat.pos_of_dvd_of_pos (joint_dvd_g hA odd_one) (g_pos hA odd_one B X)

theorem weight_odd {k : ℕ} (hk : Even k) (h6 : 6 ≤ k) : Odd (k-5) := by
  obtain ⟨m,hm⟩ := hk
  exact ⟨m-3, by omega⟩

theorem dvd_all_weights (hA : 0 < A) :
    m ∣ joint A B X ↔ ∀ k, 6 ≤ k → Even k → ∀ n, Tail A B X n → m ∣ coefficient k n := by
  rw [dvd_joint_iff hA]
  constructor
  · intro h k hk he
    exact (dvd_g_iff hA (weight_odd he hk)).mp (h _ (weight_odd he hk))
  · intro h s hs
    apply (dvd_g_iff hA hs).mpr
    have he : Even (s+5) := by obtain ⟨i, hi⟩ := hs; exact ⟨i+3, by omega⟩
    have hs1 := hs.pos
    simpa [coefficient] using h (s+5) (by omega) he

theorem vp_ge_iff [Fact (Nat.Prime p)] (hA : 0 < A) (hs : Odd s) {e : ℕ} :
    e ≤ padicValNat p (g s A B X) ↔ ∀ n, Tail A B X n → den s * p^e ∣ num s n := by
  rw [← padicValNat_dvd_iff_le (g_pos hA hs B X).ne', dvd_g_iff hA hs]
  exact forall_congr' fun n => imp_congr_right fun _ => dvd_b hs n _

theorem g_congr {C : ℤ} (h : B ≡ C [ZMOD (A : ℤ)]) :
    g s A B X = g s A C X := by
  unfold g
  congr 1
  ext z
  simp only [Set.mem_setOf_eq, tail_congr h]

theorem joint_congr {C : ℤ} (h : B ≡ C [ZMOD (A : ℤ)]) :
    joint A B X = joint A C X := by
  unfold joint
  congr 1
  ext z
  simp only [Set.mem_setOf_eq, g_congr h]

end Detector
