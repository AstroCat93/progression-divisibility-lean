import Detectors.TinyRows

/-!
# Lifting the small unit rows to every precision
-/
namespace Detector
variable {s p r x t C f X : ℕ} {B : ℤ}

theorem rem_unit (hp : p.Prime) (hc : x.Coprime p) (hr : 0 < r) :
    (x % p^r)%p ≠ 0 := by
  rw [Nat.mod_mod_of_dvd _ (dvd_pow (dvd_refl _) hr.ne')]
  exact mt Nat.dvd_of_mod_eq_zero (hp.coprime_iff_not_dvd.mp hc.symm)

theorem from_residue (hp : p.Prime) (h : x%p ≠ 0) : x.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (mt Nat.mod_eq_zero_of_dvd h)).symm

theorem score_lift (p r x t : ℕ) (hx : x < p^r) :
    score p r x t = score p r x (t%p^r) ∧ (clear p r x t ↔ clear p r x (t%p^r)) := by
  simpa only [Nat.mod_eq_of_lt hx] using score_mod p r x t

theorem clip_mono {e : ℕ} (x : ℤ) (h : e ≤ r) : clip p e x ≤ clip p r x :=
  clip_iff.mpr ⟨(clip_bound _ _ _).trans h,clip_lo _ _ _⟩

theorem score_mono {e : ℕ} (p x t : ℕ) (h : e ≤ r) : score p e x t ≤ score p r x t :=
  Nat.add_le_add (Nat.add_le_add (clip_mono _ h) (clip_mono _ h)) (clip_mono _ h)

theorem row_two (hs : Odd s) (ht : t.Coprime 2) : BestRow s 1 2 t (rowTwo t) := by
  apply best_by_score (r:=5) Nat.prime_two hs (Nat.coprime_one_right _) ht
  · intro x hx
    have ht' := rem_unit Nat.prime_two ht (by decide : 0 < 5)
    have h := residues_two.1 ⟨x%32,Nat.mod_lt _ (by decide)⟩ ⟨t%32,Nat.mod_lt _ (by decide)⟩
      (rem_unit Nat.prime_two hx (by decide : 0 < 5)) ht'
    rw [(score_mod 2 5 x t).1,addCost,if_neg (by simp),add_zero]
    exact le_trans (le_of_eq (show rowTwo t = rowTwo (t%32) by unfold rowTwo;rw [Nat.mod_mod_of_dvd t (by decide : 8 ∣ 32),Nat.mod_mod_of_dvd t (by decide : 16 ∣ 32)])) h
  · have ht' := rem_unit Nat.prime_two ht (by decide : 0 < 5)
    obtain ⟨x,hx,he,hh⟩ := residues_two.2 ⟨t%32,Nat.mod_lt _ (by decide)⟩ ht'
    have hu := score_lift 2 5 x t (by omega)
    refine ⟨x,from_residue Nat.prime_two hx,hu.2.mpr he,?_⟩
    rw [addCost,if_neg (by simp),add_zero]
    apply (hu.1.trans hh).trans
    exact (show rowTwo (t%32) = rowTwo t by unfold rowTwo;rw [Nat.mod_mod_of_dvd t (by decide : 8 ∣ 32),Nat.mod_mod_of_dvd t (by decide : 16 ∣ 32)])

theorem three_cost (hx : x.Coprime 3) (s t : ℕ) :
    addCost 3 s (x^2) t = if t%3 = 2 then padicValNat 3 s else 0 := by
  have h := Nat.prime_three.coprime_iff_not_dvd.mp hx.symm
  have hx' : x^2 % 3 = 1 := by
    rw [sq,Nat.mul_mod]
    have he : x%3=1 ∨ x%3=2 := by omega
    rcases he with he|he <;> rw [he]
  have he : 3 ∣ x^2+t ↔ t%3 = 2 := by omega
  simp [addCost,he]

def threeTotal (s t : ℕ) := rowThree t + if t%3 = 2 then padicValNat 3 s else 0

theorem row_three (hs : Odd s) (ht : t.Coprime 3) :
    BestRow s 1 3 t (threeTotal s t) := by
  have ht' := rem_unit Nat.prime_three ht (by decide : 0 < 3)
  have he : rowThree t = rowThree (t%27) := by unfold rowThree;rw [Nat.mod_mod_of_dvd t (by decide : 3 ∣ 27),Nat.mod_mod_of_dvd t (by decide : 9 ∣ 27)]
  apply best_by_score (r:=3) Nat.prime_three hs (Nat.coprime_two_right.mpr hs) ht
  · intro x hx
    rw [threeTotal,three_cost hx,(score_mod 3 3 x t).1,he]
    exact Nat.add_le_add_right (residues_three.1 ⟨x%27,Nat.mod_lt _ (by decide)⟩
      ⟨t%27,Nat.mod_lt _ (by decide)⟩ (rem_unit Nat.prime_three hx (by decide : 0 < 3)) ht') _
  · obtain ⟨x,hx,hc,hh⟩ := residues_three.2 ⟨t%27,Nat.mod_lt _ (by decide)⟩ ht'
    have hu := score_lift 3 3 x t (by omega)
    have hcp := from_residue Nat.prime_three hx
    exact ⟨x,hcp,hu.2.mpr hc,by rw [threeTotal,three_cost hcp,he];exact congrArg (· + _) (hu.1.trans hh)⟩

theorem row_seven (hs : Odd s) (ht : t.Coprime 7) (hn : ¬ 3 ∣ s) :
    BestRow s 1 7 t (rowSeven t) := by
  have hp : Nat.Prime 7 := by decide
  have hc : s.Coprime (7-1) := (Nat.coprime_two_right.mpr hs).mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm
  apply best_by_score (r:=2) hp hs hc ht
  · intro x hx
    have hl := residues_seven.1 ⟨x%7,Nat.mod_lt _ (by decide)⟩ ⟨t%7,Nat.mod_lt _ (by decide)⟩
      (rem_unit hp hx (by decide : 0 < 1)) (rem_unit hp ht (by decide : 0 < 1))
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_trans _ (score_mono _ _ _ (by decide : 1 ≤ 2))
    rw [(score_mod 7 1 x t).1,show rowSeven t = rowSeven (t%7) by unfold rowSeven;rw [Nat.mod_mod t 7]]
    exact hl
  · obtain ⟨x,hx,he,hv,hh⟩ := residues_seven.2 ⟨t%49,Nat.mod_lt _ (by decide)⟩
      (rem_unit hp ht (by decide : 0 < 2))
    have hu := score_lift 7 2 x t (by omega)
    refine ⟨x,from_residue hp hx,hu.2.mpr he,?_⟩
    rw [addCost]
    have h0 : ¬7 ∣ x.val^2+t := by
      change ¬ 7 ∣ x.val^2+t%49 at hh
      omega
    rw [if_neg (by simp [h0]),add_zero]
    apply (hu.1.trans hv).trans
    exact (show rowSeven (t%49) = rowSeven t by unfold rowSeven;rw [Nat.mod_mod_of_dvd t (by decide : 7 ∣ 49)])

def fiveTotal (s t : ℕ) : ℕ :=
  rowFive t + if t % 5 = 1 ∧ 5 ∣ s then 1 else 0

theorem row_five (hs : Odd s) (ht : t.Coprime 5) :
    BestRow s 1 5 t (fiveTotal s t) := by
  have hp : Nat.Prime 5 := by decide
  have hc : s.Coprime (5-1) := (Nat.coprime_two_right.mpr hs).pow_right 2
  have he : rowFive t = rowFive (t%25) := by
    unfold rowFive
    rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25)]
  have ht' := rem_unit hp ht (by decide : 0 < 2)
  let u : Fin 25 := ⟨t%25,Nat.mod_lt _ (by decide)⟩
  change rowFive t = rowFive u.val at he
  have hu : u.val%5 = t%5 := Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25)
  apply best_by_score (r:=2) hp hs hc ht
  · intro x hx
    let z : Fin 25 := ⟨x%25,Nat.mod_lt _ (by decide)⟩
    obtain ⟨h1,h2⟩ := residues_five.1 z u (rem_unit hp hx (by decide : 0 < 2)) ht'
    have hh : score 5 2 x t = score 5 2 z.val u.val := (score_mod 5 2 x t).1
    rw [fiveTotal,he,hh]
    split
    · rename_i h
      rcases h2 (hu.trans h.1) with hl|hd
      · have he' : rowFive u.val = 1 := by rw [rowFive,hu,h.1];decide
        omega
      · have hd' : 5 ∣ x^2+t := by
          have hz : z.val ≡ x [MOD 5] := Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25)
          exact ((((hz.pow 2).add (show u.val ≡ t [MOD 5] from hu)).dvd_iff (dvd_refl 5))).mp hd
        rw [addCost,if_pos ⟨by decide,hd'⟩]
        exact Nat.add_le_add h1 ((order_ge hp hs.pos).mpr (by rw [pow_one];exact h.2))
    · exact Nat.add_le_add h1 (Nat.zero_le _)
  · obtain ⟨h1,h2⟩ := residues_five.2 u ht'
    by_cases h : t%5 = 1 ∧ 5 ∣ s
    · obtain ⟨x,hx,hc,hh,hn⟩ := h2 (hu.trans h.1)
      have hs' := score_lift 5 2 x t (by omega)
      have hd : ¬5 ∣ x.val^2+t := by change ¬5 ∣ x.val^2 + t%25 at hn;omega
      have he' : rowFive t = 1 := by rw [rowFive,h.1];decide
      refine ⟨x,from_residue hp hx,hs'.2.mpr hc,?_⟩
      rw [addCost,if_neg (by simp [hd]),add_zero,fiveTotal,if_pos h,he']
      exact hs'.1.trans hh
    · obtain ⟨x,hx,hc,hh,hn⟩ := h1
      have hs' := score_lift 5 2 x t (by omega)
      have hz : addCost 5 s (x.val^2) t = 0 := by
        unfold addCost
        split
        · rename_i hd
          apply padicValNat.eq_zero_of_not_dvd
          intro hd'
          exact h ⟨hu.symm.trans (hn (by change 5 ∣ x.val^2+t%25;omega)),hd'⟩
        · rfl
      refine ⟨x,from_residue hp hx,hs'.2.mpr hc,?_⟩
      rw [hz,fiveTotal,if_neg h,he]
      exact congrArg (· + 0) (hs'.1.trans hh)

end Detector
