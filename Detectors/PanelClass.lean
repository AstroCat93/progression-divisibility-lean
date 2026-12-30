import Detectors.Switches

/-!
# One step and all shifts

Instead of an lcm we use the multiple 4U. This stronger auxiliary
restriction still leaves all separating factors independent.
-/
namespace Detector
open Finset
variable {p q k j v n h e s A a C X r U : ℕ} {B : ℤ} {S T : Finset ℕ} {Q : ℕ → ℕ}

def panelA (U : ℕ) (S : Finset ℕ) := 4*U * panelProduct S

theorem panel_product (h : T ⊆ S) :
    panelProduct T * panelProduct (S \ T) = panelProduct S := by
  rw [mul_comm]
  exact prod_sdiff h

theorem panel_member (h : p ∈ S) : p ∣ panelProduct S :=
  dvd_prod_of_mem (fun p => p) h

theorem Separators.compatible_panel (G : Separators S Q) (H : Panel k S) :
    (4*commonCore Q S).Coprime (panelProduct S) := by
  apply Nat.Coprime.prod_right
  intro p hp
  have ha := Nat.coprime_two_left.mpr (H.good p hp).odd
  exact (ha.pow_left 2).mul (G.unit hp).symm

theorem panel_part (H : Panel k S) (h : (4*U).Coprime (panelProduct S)) (hp : p ∈ S) :
    Part p (panelA U S) 1 (4*U * panelProduct (S.erase p)) := by
  have ho := (H.subset (erase_subset p S)).avoid (H.good _ hp).prime (not_mem_erase _ _)
  refine ⟨?_,(Nat.Coprime.of_dvd_right (panel_member hp) h).mul ho.symm⟩
  have he : panelProduct S = p * panelProduct (S.erase p) := (mul_prod_erase _ _ hp).symm
  rw [panelA,he,pow_one]
  ring

structure Settings (S T : Finset ℕ) (U C : ℕ) : Prop where
  cop : C.Coprime (panelA U S)
  base : C+1 ≡ 0 [MOD 4*U]
  yes : ∀ p ∈ T, (C:ZMod p) = -1
  no : ∀ p ∈ S, p ∉ T → (C:ZMod p) = 1

theorem choose_settings (H : Panel k S) (hu : 0 < U) (hc : (4*U).Coprime (panelProduct S))
    (h : T ⊆ S) : ∃ C, Settings S T U C := by
  have hd : S \ T ⊆ S := sdiff_subset
  have h' := (H.subset h).coprime (H.subset hd)
    (show Disjoint T (S \ T) from Finset.disjoint_left.mpr fun _ ht h => (mem_sdiff.mp h).2 ht)
  let m := 4*U * panelProduct T
  let n := panelProduct (S \ T)
  have hm : 0 < m := mul_pos (by positivity) (H.subset h).pos
  have he : m*n = panelA U S := by
    unfold m n panelA
    rw [mul_assoc,panel_product h]
  have hc' : m.Coprime n :=
    (Nat.Coprime.of_dvd_right (show n ∣ panelProduct S from
      ⟨panelProduct T,(panel_product h).symm.trans (mul_comm _ _)⟩) hc).mul h'
  obtain ⟨C,hC,hC'⟩ := Nat.chineseRemainder hc' (m-1) 1
  have hcm : C.Coprime m := hC.gcd_eq.trans (minus_unit hm)
  have hcn : C.Coprime n := hC'.gcd_eq.trans (Nat.coprime_one_left _)
  have hq := (hC.add_right 1).trans (minus_residue hm)
  refine ⟨C,he ▸ hcm.mul_right hcn,hq.of_dvd (dvd_mul_right _ _),?_,?_⟩
  · intro p hp
    exact cast_minus.mpr (hq.of_dvd (dvd_mul_of_dvd_right (panel_member hp) _))
  · intro p hp hn
    have hi := hC'.of_dvd (panel_member (mem_sdiff.mpr ⟨hp,hn⟩))
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hi

theorem Settings.reduced (R : Settings S T U C) (H : Panel k S) (hu : 0 < U) :
    Reduced (U*panelA U S) ((U*C:ℕ):ℤ) U (panelA U S) 1 C := by
  refine ⟨hu,mul_pos (mul_pos (by decide) hu) H.pos,one_pos,by rw [mul_one],
    Int.ModEq.refl _,?_,R.cop,one_dvd _⟩
  exact fun _ _ h => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _

theorem Settings.gcd (R : Settings S T U C) :
    Nat.gcd (U*panelA U S) (U*C) = U := by
  rw [Nat.gcd_mul_left,R.cop.symm.gcd_eq_one,mul_one]

theorem Settings.no_square (R : Settings S T U C) (z : ℕ)
    (he : 1*(z*z) ≡ C [MOD panelA U S]) : False := by
  have hd : 4 ∣ panelA U S := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rw [one_mul] at he
  have he' := ((he.of_dvd hd).add_right 1).trans (R.base.of_dvd (dvd_mul_right 4 U))
  have h := (cast_zero_iff _ _).mpr (Nat.modEq_zero_iff_dvd.mp he')
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at h
  exact (show ∀ z : ZMod 4, z*z+1 ≠ 0 by decide) _ h

end Detector
