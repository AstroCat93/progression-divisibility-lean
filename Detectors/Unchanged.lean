import Detectors.PanelClass

/-!
# The remaining primes are unchanged for every weight
-/
namespace Detector
open Finset
variable {p q k j v n h e s A a C C' X r U f d z : ℕ}
  {S T T' : Finset ℕ} {Q : ℕ → ℕ}

theorem Settings.no_diagonal (R : Settings S T U C) (H : Panel k S) (hu : 0 < U) :
    squares U (panelA U S) C 2 (padicValNat 2 (panelA U S)) d = [] := by
  have hA := (R.reduced H hu).ap
  have h2 : 2 ∣ panelA U S := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) _
  have h1 : 1 ≤ padicValNat 2 (panelA U S) :=
    (order_ge Nat.prime_two hA).mpr (by rw [pow_one];exact h2)
  have he : ¬(roots (panelA U S) 1 C).Nonempty := by
    rw [roots_iff hA]
    exact fun ⟨z,hz⟩ => R.no_square z hz
  rw [squares,if_pos rfl,if_neg (by omega),attached,dif_neg he]

theorem common_slots (R : Settings S T U C) (R' : Settings S T' U C')
    (H : Panel k S) (hu : 0 < U) (hp : p.Prime) (hn : p ∉ S) (z : ℕ) :
    makeSlots U (panelA U S) 1 C p z = makeSlots U (panelA U S) 1 C' p z := by
  let f := padicValNat p (panelA U S)
  have hd : p^f ∣ 4*U := ((H.avoid hp hn).pow_left f).dvd_of_dvd_mul_right
    (show p^f ∣ panelA U S from pow_padicValNat_dvd)
  have he : C % p^f = C' % p^f :=
    ((R.base.trans R'.base.symm).add_right_cancel' 1).of_dvd hd
  unfold makeSlots slots
  congr 1
  · unfold pairList
    rw [he]
  · by_cases h2 : p = 2
    · subst p
      rw [R.no_diagonal H hu,R'.no_diagonal H hu]
    · rw [squares,squares,if_neg h2,if_neg h2]

theorem base_unchanged (R : Settings S T U C) (R' : Settings S T' U C')
    (H : Panel k S) (hu : 0 < U) (hp : p.Prime) (hn : p ∉ S) (hs : Odd s) :
    p^e ∣ g s (U*panelA U S) ((U*C:ℕ):ℤ) X ↔
    p^e ∣ g s (U*panelA U S) ((U*C':ℕ):ℤ) X := by
  obtain ⟨z,hz⟩ := generator_exists hp
  rw [g_list_iff (R.reduced H hu) hp hz hs,g_list_iff (R'.reduced H hu) hp hz hs,
    common_slots R R' H hu hp hn z]

theorem all_unchanged (R : Settings S T U C) (R' : Settings S T' U C')
    (H : Panel k S) (hu : 0 < U) (hp : p.Prime) (hn : p ∉ S) :
    p^e ∣ joint (U*panelA U S) ((U*C:ℕ):ℤ) X ↔
    p^e ∣ joint (U*panelA U S) ((U*C':ℕ):ℤ) X := by
  obtain ⟨z,hz⟩ := generator_exists hp
  rw [joint_list_iff (R.reduced H hu) hp hz,joint_list_iff (R'.reduced H hu) hp hz,
    common_slots R R' H hu hp hn z]

theorem initial_same (H : Panel k S) (G : Separators S Q)
    (R : Settings S T (commonCore Q S) C) (R' : Settings S T' (commonCore Q S) C')
    (hs : Odd s) (hsk : s+5 ≤ k) (X : ℕ) :
    g s (commonCore Q S*panelA (commonCore Q S) S) ((commonCore Q S*C:ℕ):ℤ) X =
    g s (commonCore Q S*panelA (commonCore Q S) S) ((commonCore Q S*C':ℕ):ℤ) X := by
  have hu := G.pos (Subset.refl _)
  have HR := R.reduced H hu
  apply eq_pp
  intro p e hp
  by_cases hm : p ∈ S
  · have hd := (panel_part H (G.compatible_panel H) hm).pos_dvd (by decide)
    have hi : s+2 < halfOrder p := by have := (H.good p hm).large;omega
    rw [← order_ge hp (g_pos HR.pos hs _ _),← order_ge hp (g_pos HR.pos hs _ _),
        G.early_exact H hm HR hd hs hi,G.early_exact H hm (R'.reduced H hu) hd hs hi]
  exact base_unchanged R R' H hu hp hm hs

theorem simultaneous_ratio (H : Panel k S) (G : Separators S Q) (ht : T ⊆ S)
    (R : Settings S T (commonCore Q S) C) (R' : Settings S ∅ (commonCore Q S) C')
    (X : ℕ) :
    joint (commonCore Q S*panelA (commonCore Q S) S) ((commonCore Q S*C:ℕ):ℤ) X =
    joint (commonCore Q S*panelA (commonCore Q S) S) ((commonCore Q S*C':ℕ):ℤ) X *
      panelProduct T := by
  have hu := G.pos (Subset.refl _)
  have HR := R.reduced H hu
  have HR' := R'.reduced H hu
  have HT := H.subset ht
  apply eq_pp
  intro p e hp
  by_cases hm : p ∈ S
  · letI : Fact p.Prime := ⟨hp⟩
    have hd := panel_part H (G.compatible_panel H) hm
    have hv := G.off H hm HR' hd (R'.no p hm (not_mem_empty p)) X
    rw [← order_ge hp (joint_pos HR.pos _ _),
      ← order_ge hp (mul_pos (joint_pos HR.pos _ _) HT.pos),
      padicValNat.mul (joint_pos HR.pos _ _).ne' HT.pos.ne']
    unfold Estar at hv
    rw [hv,zero_add]
    by_cases hn : p ∈ T
    · have hl := G.on H hm HR (hd.pos_dvd (by decide)) (R.yes p hn) X
      unfold Estar at hl
      have ho := (HT.subset (erase_subset p T)).avoid hp (not_mem_erase _ _)
      have he : panelProduct T = p * panelProduct (T.erase p) := (mul_prod_erase _ _ hn).symm
      rw [hl,he,padicValNat.mul hp.ne_zero (HT.subset (erase_subset _ _)).pos.ne',
        padicValNat.eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp ho),add_zero,
        padicValNat.self hp.one_lt]
    · have hl := G.off H hm HR hd (R.no p hm hn) X
      unfold Estar at hl
      rw [hl,padicValNat.eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (HT.avoid hp hn))]
  · have hn := mt (show p ∈ T → p ∈ S from fun h => ht h) hm
    rw [((HT.avoid hp hn).pow_left e).dvd_mul_right]
    exact all_unchanged R R' H hu hp hm

end Detector
