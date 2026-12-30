import Detectors.Failure

/-!
# A small kernel evaluator for individual coefficients

The recursion is the ordered divisor sum with its divisibility filter
written explicitly, avoiding construction of large finite sets.
-/
namespace Detector
open Finset
variable {n a s p q b0 i : ℕ}

def pairedSummand (s d e : ℕ) :=
  if d ≤ e then phi s d e + if d = e then 0 else phi s e d else 0

theorem paired_num (s n : ℕ) :
    num s n = ∑ d ∈ n.divisors, pairedSummand s d (n/d) := by
  let L := fun x y => if x ≤ y then phi s x y else 0
  let R := fun x y => if x ≤ y then 0 else phi s x y
  have hr (x y : ℕ) : phi s x y = L x y + R x y := by
    unfold L R;split <;> simp
  rw [num]
  simp_rw [hr]
  rw [sum_add_distrib,Nat.sum_divisorsAntidiagonal L,Nat.sum_divisorsAntidiagonal' R,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  unfold L R pairedSummand
  split_ifs <;> omega

/-- Coarse square-root cutoff with a simple unrestricted fallback. -/
def sampleBound (n : ℕ) :=
  if n < 225 then 15 else if n < 2304 then 48 else if n < 36864 then 192 else n+1

theorem sampleBound_spec (n : ℕ) : n < sampleBound n * sampleBound n := by
  unfold sampleBound
  split_ifs <;> nlinarith

def scan (s n : ℕ) : ℕ → ℕ := Nat.rec 0 fun d r =>
  r + if n%d = 0 then pairedSummand s d (n/d) else 0

def direct (s n : ℕ) := scan s n (sampleBound n) / den s

theorem scan_sum (s n a : ℕ) :
    scan s n a = ∑ d ∈ range a, if n%d = 0 then pairedSummand s d (n/d) else 0 := by
  induction a with
  | zero => rw [range_zero,sum_empty];rfl
  | succ d ih =>
    rw [sum_range_succ,← ih]
    rfl

theorem scan_eq (hn : 0 < n) (ha : n < a*a) (s : ℕ) : scan s n a / den s = b s n := by
  rw [b,paired_num,scan_sum,← sum_filter]
  congr 1
  apply sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_iff_mod_eq_zero.mpr (mem_filter.mp hd).2,hn.ne'⟩
  · intro d hd hm
    have h := (Nat.mem_divisors.mp hd).1
    have hd' : a ≤ d := by
      by_contra! h'
      exact hm (mem_filter.mpr ⟨mem_range.mpr h',Nat.mod_eq_zero_of_dvd h⟩)
    exact if_neg (fun h' => (not_le.mpr ha)
      ((Nat.mul_le_mul hd' (hd'.trans h')).trans_eq (Nat.mul_div_cancel' h)))

theorem direct_eq (hn : 0 < n) (s : ℕ) : direct s n = b s n :=
  scan_eq hn (sampleBound_spec n) s

/-- A sufficient common-order ceiling for 6 and 10 to determine the
step-prime order. Positivity of the step and primality are checked separately. -/
def ceiling (A b p : ℕ) :=
  if p = 2 then
    if b%2 = 1 then if A%16 = 0 ∧ b%16 = 7 then 7 else 6
    else if (A%72 = 0 ∧ (b%72 = 42 ∨ b%72 = 66)) ∨
        (A = 144 ∧ (b = 84 ∨ b = 132)) then 4 else 2
  else if p = 3 then if b%3 = 0 then 1 else 3
  else if p = 5 then if b%5 = 4 then 2 else 1
  else if p = 7 then 1 else 0

/-- At least one of the two measured orders is small enough. -/
def sampled (p e n : ℕ) : Bool :=
  0 < n && (direct 1 n % p^(e+1) != 0 || direct 5 n % p^(e+1) != 0)

def boundedSample (A b p : ℕ) : Bool :=
  (A == 208 && p == 13 && (b == 56 || b == 88)) ||
  (List.range 11).any fun j => sampled p (ceiling A b p) (b+A*j)

def checkPair (p q : ℕ) : Bool :=
  (List.range (208/(p*q^2))).all fun i =>
    (List.range (p*q*(i+1))).all fun j =>
      boundedSample (p*q^2*(i+1)) (q*j) p

def checkOther (q : ℕ) : Bool :=
  (List.range 53).all fun p => if p.Prime ∧ p ≠ q then checkPair p q else true

end Detector
