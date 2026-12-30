import Detectors.Minimum

/-!
# Effective reduction and coprime parts by repeated gcd

Neither this reduction nor the coprime part of a gamma factor needs its
prime factorization.
-/
namespace Detector
variable {A a C U L p z f d w s X e n m : ℕ} {B : ℤ}

def peel (a n : ℕ) : ℕ × ℕ :=
  if 0 < n ∧ 1 < Nat.gcd n a then
    let q := Nat.gcd n a
    let b := peel a (n/q)
    (q*b.1,b.2)
  else (1,n)
termination_by n
decreasing_by apply Nat.div_lt_self <;> omega

theorem peel_spec (a : ℕ) (hn : 0 < n) :
    n = (peel a n).1 * (peel a n).2 ∧
      Supported (peel a n).1 a ∧ (peel a n).2.Coprime a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [peel]
    split
    · rename_i h
      let q := n.gcd a
      have hd : q ∣ n := Nat.gcd_dvd_left _ _
      have hm := Nat.mul_div_cancel' hd
      have ht := ih (n/q) (Nat.div_lt_self hn h.2)
        (Nat.div_pos (Nat.le_of_dvd hn hd) (by unfold q;omega))
      refine ⟨?_,?_,ht.2.2⟩
      · change n = q * (peel a (n/q)).1 * (peel a (n/q)).2
        rw [mul_assoc,← ht.1,hm]
      · exact fun p hp hd => (hp.dvd_mul.mp hd).elim
          (fun h => h.trans (Nat.gcd_dvd_right n a)) (ht.2.1 p hp)
    · rename_i h
      have hg := Nat.gcd_pos_of_pos_left a hn
      exact ⟨(one_mul n).symm,fun _ hp hd => (hp.not_dvd_one hd).elim,
        show n.gcd a = 1 by omega⟩

structure ClassData where
  U : ℕ
  a : ℕ
  L : ℕ
  C : ℕ
deriving Repr

def decompose (A : ℕ) (B : ℤ) : ClassData :=
  let b := (B % A).toNat
  let D := A.gcd b
  let a := A/D
  let q := peel a D
  ⟨q.1,a,q.2,q.2*(b/D)⟩

theorem decompose_spec (ha : 0 < A) (B : ℤ) :
    let q := decompose A B
    Reduced A B q.U q.a q.L q.C := by
  let b := (B % A).toNat
  let D := A.gcd b
  let a := A/D
  have he : (b:ℤ) ≡ B [ZMOD (A:ℤ)] := by
    unfold b
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.mod_modEq _ _
  have hD : 0 < D := Nat.gcd_pos_of_pos_left _ ha
  have hA : D*a = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : D*(b/D) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hc : (b/D).Coprime a := (Nat.coprime_div_gcd_div_gcd hD).symm
  obtain ⟨h,hU,hL⟩ := peel_spec a hD
  let U := (peel a D).1
  let L := (peel a D).2
  change Reduced A B U a L (L*(b/D))
  have hl : D = U*L := h
  refine ⟨Nat.pos_of_dvd_of_pos ⟨L,hl⟩ hD,
    Nat.pos_of_dvd_of_pos ⟨D,hA.symm.trans (mul_comm _ _)⟩ ha,
    Nat.pos_of_dvd_of_pos ⟨U,hl.trans (mul_comm _ _)⟩ hD,?_,?_,hU,hL.mul hc,dvd_mul_right _ _⟩
  · exact hA.symm.trans (by calc
      D*a = (U*L)*a := congrArg (·*a) hl
      _ = U*(a*L) := by ring)
  · rwa [← mul_assoc,← hl,hb]

def away (a n : ℕ) := (peel a n).2

theorem away_unit (hn : 0 < n) : (away a n).Coprime a :=
  (peel_spec a hn).2.2

theorem away_iff (hp : p.Prime) (ha : ¬ p ∣ a) (hn : 0 < n) :
    p^e ∣ away a n ↔ p^e ∣ n := by
  obtain ⟨he,hs,_⟩ := peel_spec a hn
  have hc := hp.coprime_iff_not_dvd.mpr (mt (hs p hp) ha)
  exact ((hc.pow_left e).dvd_mul_left).symm.trans
    (congrArg (fun t => p^e ∣ t) he.symm).to_iff

end Detector
