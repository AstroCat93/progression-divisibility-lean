import Detectors.Mixed
import Detectors.Samples

/-!
# Passing from a finite upper witness to all weights
-/
namespace Detector
variable {A p e s X n r : ℕ}

theorem coefficient_ceiling (hp : p.Prime) (hd : p ∣ A) (hn : 0 < n)
    (ht : n ≡ r [MOD A]) (he : e ≤ ceiling A r p)
    (h1 : p^e ∣ b 1 n) (h5 : p^e ∣ b 5 n) (hs : Odd s) : p^e ∣ b s n := by
  unfold ceiling at he
  by_cases h : p = 2
  · subst p
    rw [if_pos rfl] at he
    split at he
    · rename_i hr
      have ho : n%2 = r%2 := ht.of_dvd hd
      split at he
      · rename_i h
        exact lower16 hn he ((show n%16 = r%16 from
          ht.of_dvd (Nat.dvd_iff_mod_eq_zero.mpr h.1)).trans h.2) hs
      exact low_odd_two (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (ho.trans hr))) he h1 h5 hs
    split at he
    · rename_i hex
      by_cases h' : s = 1
      · exact h'.symm ▸ h1
      have hh : n%72 = 42 ∨ n%72 = 66 ∨ n%144 = 84 ∨ n%144 = 132 := by
        rcases hex with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · have ht' : n%72 = r%72 := ht.of_dvd (Nat.dvd_iff_mod_eq_zero.mpr ha)
          omega
        · subst A
          have ht' : n%144 = r%144 := ht
          omega
      exact (pow_dvd_pow 2 he).trans (mixed_classes hh hs (by obtain ⟨i,hi⟩ := hs;omega))
    exact low_even_two hn he h1 h5 hs
  rw [if_neg h] at he
  split at he
  · subst p
    apply low_three _ h1 h5 hs
    split at he
    · exact .inl he
    rename_i hr
    have ht' : n%3 = r%3 := ht.of_dvd hd
    exact .inr ⟨(hp.coprime_iff_not_dvd.mpr (fun h => hr
      (ht'.symm.trans (Nat.mod_eq_zero_of_dvd h)))).symm,he⟩
  split at he
  · subst p
    apply low_five _ h1 h5 hs
    split at he
    · rename_i hr
      exact .inr ⟨(show n%5 = r%5 from ht.of_dvd hd).trans hr,he⟩
    exact .inl he
  split at he
  · subst p;exact low_seven he h1 h5 hs
  rw [Nat.eq_zero_of_le_zero he,pow_zero]
  exact one_dvd _

theorem minimum_lower (hp : p.Prime) (ha : 0 < A) (hd : p ∣ A)
    (h : min (E p 6 A r X) (E p 10 A r X) ≤ ceiling A r p) :
    Estar p A r X = min (E p 6 A r X) (E p 10 A r X) := by
  let e := min (E p 6 A r X) (E p 10 A r X)
  have h1 : p^e ∣ g 1 A r X :=
    (order_ge hp (g_pos ha odd_one _ _)).mp (min_le_left _ _)
  have h5 : p^e ∣ g 5 A r X :=
    (order_ge hp (g_pos ha (by decide : Odd 5) _ _)).mp (min_le_right _ _)
  apply le_antisymm
  · apply le_min
    · exact (order_ge hp (g_pos ha odd_one _ _)).mpr
        (pow_padicValNat_dvd.trans (joint_dvd_g ha odd_one))
    · exact (order_ge hp (g_pos ha (by decide : Odd 5) _ _)).mpr
        (pow_padicValNat_dvd.trans (joint_dvd_g ha (by decide : Odd 5)))
  apply (order_ge hp (joint_pos ha _ _)).mpr
  rw [dvd_joint_iff ha]
  intro s hs
  rw [dvd_g_iff ha hs]
  intro n hn
  exact coefficient_ceiling hp hd hn.1 (Int.natCast_modEq_iff.mp hn.2.2) h
    ((dvd_g_iff ha odd_one).mp h1 _ hn) ((dvd_g_iff ha (by decide : Odd 5)).mp h5 _ hn) hs

theorem sample_implies (hp : p.Prime) (ha : 0 < A) (hd : p ∣ A)
    (h : boundedSample A r p = true)
    (hf : Estar p A r X ≠ min (E p 6 A r X) (E p 10 A r X)) :
    A = 208 ∧ p = 13 ∧ (r = 56 ∨ r = 88) := by
  simp only [boundedSample,sampled,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    bne_iff_ne,List.any_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨hA,hp'⟩,hr⟩|⟨j,_,hn,hg⟩
  · exact ⟨hA,hp',hr⟩
  exfalso
  apply hf
  apply minimum_lower hp ha hd
  by_contra! ht
  let n := r+A*j
  have hnn : Tail A r 0 n := by
    refine ⟨hn,Nat.zero_le _,Int.natCast_modEq_iff.mpr ?_⟩
    simp [n,Nat.ModEq,Nat.add_mod]
  have aux (s : ℕ) (hs : Odd s)
      (he : ceiling A r p < padicValNat p (g s A r X)) :
      direct s n % p^(ceiling A r p+1) = 0 := by
    rw [direct_eq hn]
    apply Nat.mod_eq_zero_of_dvd
    rw [g_tail ha hs _ _ 0] at he
    exact (dvd_g_iff ha hs).mp ((order_ge hp (g_pos ha hs _ _)).mp he) n hnn
  exact hg.elim (fun h => h (aux 1 odd_one (lt_min_iff.mp ht).1))
    (fun h => h (aux 5 (by decide) (lt_min_iff.mp ht).2))

end Detector
