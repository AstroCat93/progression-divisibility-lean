import Detectors.Calculator
import Detectors.LineLower

/-!
# Selecting a finite collection of separating primes

One auxiliary prime is chosen per requested factor. Its residue has the
prescribed half order there and is −1 at every other requested factor.
-/
namespace Detector
open Finset
variable {p q k j v n h e : ℕ} {S : Finset ℕ}

def halfOrder (p : ℕ) := (p-1)/2

structure Eligible (k p : ℕ) : Prop where
  prime : p.Prime
  residue : p % 4 = 3
  large : k - 3 < halfOrder p

structure Panel (k : ℕ) (S : Finset ℕ) : Prop where
  six : 6 ≤ k
  good : ∀ p ∈ S, Eligible k p

theorem Eligible.half (H : Eligible k p) : 2*halfOrder p = p-1 ∧ Odd (halfOrder p) := by
  have := H.residue
  unfold halfOrder
  exact ⟨by omega,Nat.odd_iff.mpr (by omega)⟩

theorem Eligible.bound (H : Eligible k p) (hk : 6 ≤ k) :
    5 ≤ halfOrder p ∧ 11 ≤ p ∧ halfOrder p < p := by
  have hh := H.large
  have hh' := Nat.odd_iff.mp H.half.2
  have he := H.half.1
  omega

theorem Eligible.odd (H : Eligible k p) : Odd p :=
  Nat.odd_iff.mpr (by have := H.residue; omega)

theorem Eligible.order (H : Eligible k p) {x : ℕ} (hx : x.Coprime p) :
    ((x:ZMod p)^halfOrder p)^2 = 1 := by
  letI : Fact p.Prime := ⟨H.prime⟩
  rw [← pow_mul,mul_comm,H.half.1]
  exact ZMod.pow_card_sub_one_eq_one ((ZMod.isUnit_iff_coprime x p).mpr hx).ne_zero

/-- The product of all primes in a panel. -/
def panelProduct (S : Finset ℕ) := ∏ p ∈ S, p

theorem Panel.pos (H : Panel k S) : 0 < panelProduct S :=
  prod_pos fun _ hp => (H.good _ hp).prime.pos

theorem Panel.subset (H : Panel k S) {T : Finset ℕ} (h : T ⊆ S) : Panel k T :=
  ⟨H.six,fun _ hp => H.good _ (h hp)⟩

theorem Panel.avoid (H : Panel k S) (hp : p.Prime) (h : p ∉ S) :
    p.Coprime (panelProduct S) :=
  Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (H.good q hq).prime).mpr
    (fun he => h (he ▸ hq))

theorem Panel.coprime (H : Panel k S) {T : Finset ℕ} (H' : Panel k T) (hd : Disjoint S T) :
    (panelProduct S).Coprime (panelProduct T) := by
  apply Nat.coprime_comm.mpr
  exact Nat.Coprime.prod_right fun p hp =>
    (H'.avoid (H.good p hp).prime (Finset.disjoint_left.mp hd hp)).symm

structure Separator (S : Finset ℕ) (p q : ℕ) : Prop where
  prime : q.Prime
  unit : q.Coprime p
  full : ∀ j : ℕ, (q:ZMod p)^j = 1 ↔ halfOrder p ∣ j
  other : ∀ r ∈ S, r ≠ p → (q:ZMod r) = -1

theorem minus_residue {v : ℕ} (hv : 0 < v) : (v-1)+1 ≡ 0 [MOD v] := by
  rw [Nat.sub_add_cancel hv,Nat.modEq_zero_iff_dvd]

theorem minus_unit {v : ℕ} (hv : 0 < v) : (v-1).Coprime v := by
  apply Nat.coprime_of_dvd
  intro p hp h h'
  exact hp.not_dvd_one ((Nat.dvd_add_right h).mp (by rw [Nat.sub_add_cancel hv];exact h'))

theorem cast_minus {x p : ℕ} : (x:ZMod p) = -1 ↔ x+1 ≡ 0 [MOD p] := by
  rw [eq_neg_iff_add_eq_zero,← Nat.cast_one (R := ZMod p),← Nat.cast_add,cast_zero_iff,
    Nat.modEq_zero_iff_dvd]

theorem Panel.separator (H : Panel k S) (hp : p ∈ S) : ∃ q, Separator S p q := by
  have E := H.good _ hp
  have hp2 : p ≠ 2 := by have := (E.bound H.six).2.1;omega
  obtain ⟨z,hz⟩ := generator_exists E.prime
  have ho := H.subset (erase_subset p S)
  let V := panelProduct (S.erase p)
  have hv : 0 < V := ho.pos
  have hc : p.Coprime V := ho.avoid E.prime (not_mem_erase _ _)
  obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder hc (z^2) (V-1)
  have hbp : b.Coprime p := hb.gcd_eq.trans (hz.cop.pow_left _)
  have hbv : b.Coprime V := hb'.gcd_eq.trans (minus_unit hv)
  letI : NeZero (p*V) := ⟨(mul_pos E.prime.pos hv).ne'⟩
  obtain ⟨q,_,hq,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime b _).mpr (hbp.mul_right hbv)) 2
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  have hqz := (hm.of_dvd (dvd_mul_right _ _)).trans hb
  refine ⟨q,hq,hqz.gcd_eq.trans (hz.cop.pow_left _),?_,?_⟩
  · intro j
    rw [← Nat.cast_pow,← Nat.cast_one (R := ZMod p),ZMod.natCast_eq_natCast_iff]
    have hh := hqz.pow j
    rw [← pow_mul] at hh
    rw [← Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),E.half.1,← hz.period hp2]
    exact ⟨hh.symm.trans,hh.trans⟩
  · intro r hr hrp
    have hrV : r ∣ V := dvd_prod_of_mem (fun x => x) (mem_erase.mpr ⟨hrp,hr⟩)
    exact cast_minus.mpr ((((hm.of_dvd (dvd_mul_left _ _)).trans hb').add_right 1).trans
      (minus_residue hv) |>.of_dvd hrV)

theorem Separator.pow_half (H : Separator S p q) : (q:ZMod p)^halfOrder p = 1 :=
  (H.full _).mpr (dvd_refl _)

theorem Separator.neq {q' p' : ℕ} (E : Eligible k p) (h : p ∈ S)
    (H : Separator S p q) (H' : Separator S p' q') (hn : p ≠ p') : q ≠ q' := by
  letI : Fact p.Prime := ⟨E.prime⟩
  intro he
  have hz := H.pow_half
  rw [he,H'.other p h hn,E.half.2.neg_pow,one_pow] at hz
  have he2 : (2:ZMod p) = 0 := by
    linear_combination -hz
  have hd : p ∣ 2 := (cast_zero_iff _ _).mp (by simpa only [Nat.cast_ofNat] using he2)
  have hl := Nat.le_of_dvd (by decide : 0 < 2) hd
  have := E.residue
  omega

theorem Separator.at_all {r : ℕ} (H : Separator S p q) (hr : r ∈ S) :
    q.Coprime r := by
  by_cases he : r = p
  · subst r;exact H.unit
  have h : q+1 ≡ 0 [MOD r] := cast_minus.mp (H.other _ hr he)
  apply Nat.coprime_of_dvd
  intro b hb hd h'
  exact hb.not_dvd_one ((Nat.dvd_add_right hd).mp (h'.trans (Nat.modEq_zero_iff_dvd.mp h)))

end Detector
