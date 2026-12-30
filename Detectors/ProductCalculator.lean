import Detectors.Calculator

/-!
# Factored evaluation of the very same finite lists

The unoptimized path is still available as exactG and exactJoint. Replacing
repeated divisor enumerations by products over prime powers makes the examples
with a large fixed factor practical. All substitutions are proved equalities.
-/
namespace Detector
open Finset

def factoredMoment (u v n : ℕ) : ℕ :=
  if n = 0 then moment u v n
  else ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p + 1),
    (p^i)^u * (p^(n.factorization p-i))^v

theorem factoredMoment_eq (u v n : ℕ) : factoredMoment u v n = moment u v n := by
  unfold factoredMoment
  split
  · rfl
  rename_i hn
  unfold moment
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
    (ArithmeticFunction.isMultiplicative_pow.mul ArithmeticFunction.isMultiplicative_pow) hn]
  symm
  exact Finset.prod_congr n.support_factorization fun p hp =>
    moment_pp u v (Nat.prime_of_mem_primeFactors hp) _

def factoredTau (n : ℕ) : ℕ :=
  if n = 0 then tau n else ∏ p ∈ n.primeFactors, (n.factorization p + 1)

theorem factoredTau_eq (n : ℕ) : factoredTau n = tau n := by
  unfold factoredTau
  split
  · rfl
  rename_i hn
  exact (Nat.card_divisors hn).symm

def factoredSigma (s n : ℕ) : ℕ := factoredMoment s 0 n

theorem factoredSigma_eq (s n : ℕ) : factoredSigma s n = sigma s n := by
  rw [factoredSigma,factoredMoment_eq,moment_zero]

def productGamma (s U L : ℕ) :=
  if s = 1 then (factoredSigma 1 U).gcd (factoredSigma 3 U)
  else (factoredSigma s U).gcd ((factoredSigma (s+2) U).gcd (L^2*factoredSigma (s-2) U))

def productGammaStar (U : ℕ) :=
  (range (factoredTau U)).gcd fun i => factoredSigma (2*i+1) U

theorem productGamma_eq (s U L : ℕ) : productGamma s U L = gamma s U L := by
  simp only [productGamma,factoredSigma_eq,gamma]

theorem productGammaStar_eq (U : ℕ) : productGammaStar U = gammaStar U := by
  simp only [productGammaStar,factoredTau_eq,factoredSigma_eq,gammaStar]

def Slot.factoredWidth (S : Slot) :=
  match S with
  | .fixed h _ _ | .pair h _ _ _ => 2 * factoredTau h
  | .diag h _ => factoredTau h

theorem Slot.factoredWidth_eq (S : Slot) : S.factoredWidth = S.width := by
  cases S <;> simp only [Slot.width,Slot.factoredWidth,factoredTau_eq]

def factoredW (s h : ℕ) (x y : ℤ) : ℤ :=
  (factoredMoment s 0 h : ℤ) * x^s - factoredMoment s 2 h * x^s * y^2 -
    factoredMoment (s+2) 0 h * x^(s+2) + factoredMoment (s+2) 2 h * x^(s+2) * y^2

def factoredK (s h : ℕ) (x T : ℤ) : ℤ :=
  ((factoredMoment s 0 h : ℤ) + factoredMoment (s+2) 2 h * T^2) * (x^(2*s+2) + x^2*T^s) -
  factoredMoment s 2 h * (x^(2*s)*T^2 + x^4*T^s) -
  factoredMoment (s+2) 0 h * (x^(2*s+4) + T^(s+2))

def Slot.factoredValue (S : Slot) (s : ℕ) : ℕ :=
  match S with
  | .fixed h x t => (factoredK s h x t).natAbs
  | .pair h x y flip =>
      let z := if flip then -(y:ℤ) else (y:ℤ)
      (factoredW s h x z + factoredW s h z x).natAbs
  | .diag h z => (factoredW s h z z).natAbs

theorem Slot.factoredValue_eq (S : Slot) (s : ℕ) : S.factoredValue s = S.value s := by
  cases S <;> simp only [Slot.factoredValue,Slot.value,Slot.eval,factoredK,factoredW,
    factoredMoment_eq,K,F,P,W]

def productLocalG (V : List Slot) (p s : ℕ) :=
  (V.toFinset.gcd fun S => S.factoredValue s) / p^(cost p s)

def productLocalJoint (V : List Slot) (p : ℕ) :=
  let upper := V.toFinset.gcd fun S =>
    (range S.factoredWidth).gcd fun i => S.factoredValue (2*i+3)
  (productLocalG V p 1).gcd (upper / p^(cost p 3))

theorem productLocalG_eq (V : List Slot) (p s : ℕ) :
    productLocalG V p s = localG V p s := by
  simp only [productLocalG,Slot.factoredValue_eq,localG,raw]

theorem productLocalJoint_eq (V : List Slot) (p : ℕ) :
    productLocalJoint V p = localJoint V p := by
  simp only [productLocalJoint,productLocalG_eq,Slot.factoredValue_eq,Slot.factoredWidth_eq,
    localJoint,higher]

def productG (k A : ℕ) (B : ℤ) :=
  let q := decompose A B
  assemble q.a (productGamma (k-5) q.U q.L) fun p =>
    padicValNat p (productLocalG (makeSlots q.U q.a q.L q.C p (generator p)) p (k-5))

def productJoint (A : ℕ) (B : ℤ) :=
  let q := decompose A B
  assemble q.a (productGammaStar q.U) fun p =>
    padicValNat p (productLocalJoint (makeSlots q.U q.a q.L q.C p (generator p)) p)

theorem productG_eq (k A : ℕ) (B : ℤ) : productG k A B = exactG k A B := by
  simp only [productG,productGamma_eq,productLocalG_eq,exactG]
  rfl

theorem productJoint_eq (A : ℕ) (B : ℤ) : productJoint A B = exactJoint A B := by
  simp only [productJoint,productGammaStar_eq,productLocalJoint_eq,exactJoint]
  rfl

theorem productG_spec {k A : ℕ} (ha : 0 < A) (hk : Even k) (h6 : 6 ≤ k) (B : ℤ) (X : ℕ) :
    productG k A B = G k A B X :=
  (productG_eq k A B).trans (exactG_spec ha hk h6 B X)

theorem productJoint_spec {A : ℕ} (ha : 0 < A) (B : ℤ) (X : ℕ) :
    productJoint A B = joint A B X :=
  (productJoint_eq A B).trans (exactJoint_spec ha B X)

end Detector
