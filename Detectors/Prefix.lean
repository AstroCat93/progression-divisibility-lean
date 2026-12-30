import Detectors.Unchanged

/-!
# Theorem 6. Indistinguishable initial gcds

The factors of a panel serve as indices themselves. The construction works
for every finite panel, including the harmless empty case.
-/
namespace Detector
open Finset
variable {K p k A D : ℕ} {S T T' : Finset ℕ} {B : Finset ℕ → ℕ}

structure PrefixFamily (K : ℕ) (S : Finset ℕ) (A D : ℕ) (B : Finset ℕ → ℕ) : Prop where
  step : 0 < A
  common : 0 < D
  gcd : ∀ T ⊆ S, Nat.gcd A (B T) = D
  same : ∀ T ⊆ S, ∀ k : ℕ, Even k → 6 ≤ k → k ≤ K → ∀ X : ℕ,
    G k A (B T) X = G k A (B ∅) X
  ratio : ∀ T ⊆ S, ∀ X : ℕ,
    joint A (B T) X = joint A (B ∅) X * ∏ p ∈ T, p

theorem Separators.family {Q : ℕ → ℕ} (G : Separators S Q) (H : Panel K S) :
    ∃ B, PrefixFamily K S (commonCore Q S * panelA (commonCore Q S) S) (commonCore Q S) B := by
  let U := commonCore Q S
  have hu : 0 < U := G.pos (Subset.refl S)
  have hc (T : Finset ℕ) : ∃ C, T ⊆ S → Settings S T U C := by
    by_cases ht : T ⊆ S
    · obtain ⟨C,hC⟩ := choose_settings H hu (G.compatible_panel H) ht
      exact ⟨C,fun _ => hC⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  let C := fun T => Classical.choose (hc T)
  have hh (T : Finset ℕ) (ht : T ⊆ S) : Settings S T U (C T) :=
    Classical.choose_spec (hc T) ht
  have h0 := hh ∅ (empty_subset _)
  refine ⟨fun T => U*C T,(h0.reduced H hu).pos,hu,
    fun T ht => (hh T ht).gcd,?_,fun T ht X => simultaneous_ratio H G ht (hh T ht) h0 X⟩
  intro T ht k he h6 hk X
  exact initial_same H G (hh T ht) h0 (weight_odd he h6) (by omega) X

theorem indistinguishable (H : Panel K S) :
    ∃ A D B, PrefixFamily K S A D B := by
  obtain ⟨Q,G⟩ := H.choose
  obtain ⟨B,hB⟩ := G.family H
  exact ⟨_,_,B,hB⟩

theorem Panel.product_injective (H : Panel K S) (ht : T ⊆ S) (ht' : T' ⊆ S)
    (he : panelProduct T = panelProduct T') : T = T' := by
  ext p
  constructor
  · intro hp
    by_contra hn
    have h := (H.good _ (ht hp)).prime
    exact h.coprime_iff_not_dvd.mp ((H.subset ht').avoid h hn) (he ▸ panel_member hp)
  · intro hp
    by_contra hn
    have h := (H.good _ (ht' hp)).prime
    exact h.coprime_iff_not_dvd.mp ((H.subset ht).avoid h hn) (he.symm ▸ panel_member hp)

theorem PrefixFamily.count (F : PrefixFamily K S A D B) (H : Panel K S) (X : ℕ) :
    (S.powerset.image (fun T => joint A (B T) X)).card = 2^S.card := by
  rw [← Finset.card_powerset,Finset.card_image_of_injOn]
  intro T ht T' ht' he
  have h := mem_powerset.mp ht
  have h' := mem_powerset.mp ht'
  change joint A (B T) X = joint A (B T') X at he
  rw [F.ratio _ h,F.ratio _ h'] at he
  exact H.product_injective h h' (Nat.mul_left_cancel (joint_pos F.step _ _) he)

theorem eligible_large (K M : ℕ) : ∃ p, M < p ∧ Eligible K p := by
  obtain ⟨p,hp,hq,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide)) (M+2*K+10)
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  exact ⟨p,by omega,hq,hm,by unfold halfOrder;omega⟩

theorem panel_exists (hK : 6 ≤ K) (t : ℕ) : ∃ S, Panel K S ∧ S.card = t := by
  induction t with
  | zero => exact ⟨∅,⟨hK,by simp⟩,rfl⟩
  | succ t ih =>
    obtain ⟨S,H,h⟩ := ih
    obtain ⟨p,hp,hq⟩ := eligible_large K (S.sup id)
    have hn : p ∉ S := fun hm => (not_le_of_gt hp) (le_sup (f:=id) hm)
    refine ⟨insert p S,⟨hK,?_⟩,by rw [card_insert_of_not_mem hn,h]⟩
    intro q hq'
    rcases mem_insert.mp hq' with rfl|he
    · exact hq
    · exact H.good _ he

theorem arbitrary_multiplicity (hK : 6 ≤ K) (t : ℕ) :
    ∃ S A D B, PrefixFamily K S A D B ∧ ∀ X : ℕ,
      (S.powerset.image (fun T => joint A (B T) X)).card = 2^t := by
  obtain ⟨S,H,h⟩ := panel_exists hK t
  obtain ⟨A,D,B,F⟩ := indistinguishable H
  exact ⟨S,A,D,B,F,fun X => (F.count H X).trans (by rw [h])⟩

theorem arbitrarily_large_ratio (hK : 6 ≤ K) (M : ℕ) :
    ∃ p A C D : ℕ, M < p ∧ p.Prime ∧ 0 < A ∧ A.gcd C = A.gcd D ∧
      (∀ k, Even k → 6 ≤ k → k ≤ K → ∀ X, G k A C X = G k A D X) ∧
      ∀ X, joint A C X = joint A D X * p := by
  obtain ⟨p,hp,h⟩ := eligible_large K M
  have H : Panel K {p} := ⟨hK,fun q hq => by rw [mem_singleton.mp hq];exact h⟩
  obtain ⟨A,D,B,F⟩ := indistinguishable H
  exact ⟨p,A,B {p},B ∅,hp,h.prime,F.step,
    (F.gcd _ (Subset.refl _)).trans (F.gcd _ (empty_subset _)).symm,
    F.same _ (Subset.refl _),fun X => by rw [F.ratio _ (Subset.refl _),prod_singleton]⟩


/-- The concrete separating primes from the two-factor example. -/
def chosenPair (p : ℕ) : ℕ := if p = 23 then 1409 else 643

set_option maxRecDepth 4096 in
theorem paired_primes : Separators {23,47} chosenPair := by
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl
  · letI : Fact (Nat.Prime 11) := ⟨by decide⟩
    have h : orderOf ((chosenPair 23:ℕ):ZMod 23) = 11 :=
      orderOf_eq_prime (by decide) (by decide)
    refine ⟨by decide +kernel,by decide,fun j => ?_,?_⟩
    · rw [← orderOf_dvd_iff_pow_eq_one,h]
      rfl
    · intro r hr hne
      obtain rfl := mem_singleton.mp ((mem_insert.mp hr).resolve_left hne)
      decide
  · letI : Fact (Nat.Prime 23) := ⟨by decide⟩
    have h : orderOf ((chosenPair 47:ℕ):ZMod 47) = 23 :=
      orderOf_eq_prime (by decide) (by decide)
    refine ⟨by decide,by decide,fun j => ?_,?_⟩
    · rw [← orderOf_dvd_iff_pow_eq_one,h]
      rfl
    · intro r hr hne
      obtain rfl := (mem_insert.mp hr).resolve_right (mt mem_singleton.mp hne)
      decide

theorem paired_example :
    ∃ B, PrefixFamily 12 {23,47}
      (commonCore chosenPair {23,47} * panelA (commonCore chosenPair {23,47}) {23,47})
      (commonCore chosenPair {23,47}) B := by
  apply paired_primes.family
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl <;> exact ⟨by decide,by decide,by decide⟩

set_option maxRecDepth 4096 in
theorem wrong_sign (j : ℕ) : 23 ∣ sigma j (277^22) := by
  rw [← cast_zero_iff,sigma_pp _ (by decide : Nat.Prime 277)]
  simp only [Nat.cast_sum,Nat.cast_pow,show ((277:ℕ):ZMod 23) = 1 by decide,one_pow]
  simp
  decide

end Detector
