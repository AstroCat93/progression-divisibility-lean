import Detectors.EvenBound
import Detectors.SmallSteps

/-!
# Two mixed dyadic factors

Only the step-72 and step-144 residue classes in the finite check need
these extra lower bounds. The following tests cover all higher weights.
-/
namespace Detector
variable {h t s n e : ℕ}

def MixedCheck (h : ℕ) : Prop :=
  ∀ a : Fin (2*tau h), ∀ i : Fin 6, ∀ j : Fin 4,
    K (2*a.1+3) h ((5:ZMod 128)^i.1) (3*5^j.1) = 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem mixed6 : MixedCheck 6 := by unfold MixedCheck;decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem mixed12 : MixedCheck 12 := by unfold MixedCheck;decide +kernel

theorem mixed_pass (hh : MixedCheck h) (hs : Odd s) (hs' : 3 ≤ s) :
    Pass (fixedList h 5 3 5) s 128 := by
  rw [pass_fixed]
  intro i hi j hj
  rw [Nat.cast_ofNat,Nat.cast_ofNat]
  have hu := ((ZMod.isUnit_iff_coprime 5 128).mpr (by decide)).pow i
  obtain ⟨r,hr⟩ := hs
  rw [show s = 2*(r-1)+3 by omega]
  exact K_weights h hu (fun a ha => hh ⟨a,ha⟩ ⟨i,hi⟩ ⟨j,hj⟩) _

theorem mixed_lower (hh : MixedCheck h) (hc : h.Coprime t)
    (ht : t ≡ 3 [MOD 4]) (hs : Odd s) (hs' : 3 ≤ s) : 2^4 ∣ b s (h*t) := by
  rw [b_pp Nat.prime_two hs,cost_two (by omega),← cast_zero_iff]
  apply num_zero _ hc
  · intro x y he
    have hxy : x*y ≡ 3 [MOD 4] := he ▸ ht
    have hu := class_unit (show 0 < 2 by decide) (by decide : Nat.Coprime 3 2) hxy
    exact fixed_pair Nat.prime_two (show Part 2 4 2 1 from ⟨rfl,by decide⟩)
      (by decide : Nat.Coprime 3 4) (by decide) (fun _ => le_rfl) gen2 (mixed_pass hh hs hs')
      (Nat.coprime_mul_iff_left.mp hu).1 hxy
  · intro z he
    exact (no_square_mod (dvd_refl 4) (by decide : ∀ z : ZMod 4, z*z ≠ (↑(3:ℕ):ZMod 4))
      z (by rw [one_mul,he];exact ht)).elim

theorem lower16 (hn : 0 < n) (he : e ≤ 7) (h : n%16 = 7) (hs : Odd s) : 2^e ∣ b s n := by
  have H : Tests 1 1 (2^4) 1 7 (2^10) :=
    sharp_raw (dvd_refl 16) (Nat.ModEq.refl 7) pair_sharp_two (by decide)
  have hd : 2^9 ∣ g 1 16 7 0 ∧ 2^7 ∣ joint 16 7 0 :=
    sharp_lower Nat.prime_two (by decide) (by decide) (by decide) H
      (by rw [cost_two_first]) (by rw [cost_two (by decide)]) 0
  have hh : Tail 16 7 0 n := ⟨hn,Nat.zero_le _,Int.natCast_modEq_iff.mpr (show n ≡ 7 [MOD 16] from h)⟩
  exact (pow_dvd_pow 2 he).trans ((dvd_g_iff (by decide) hs).mp
    ((dvd_joint_iff (by decide)).mp hd.2 s hs) n hh)

theorem mixed_classes (hn : n%72 = 42 ∨ n%72 = 66 ∨ n%144 = 84 ∨ n%144 = 132)
    (hs : Odd s) (hs' : 3 ≤ s) : 2^4 ∣ b s n := by
  have hc (t : ℕ) (hr : t%12 = 7 ∨ t%12 = 11) :
      (6:ℕ).Coprime t ∧ (12:ℕ).Coprime t := by
    have hh : t.Coprime 12 := by
      rcases hr with hr | hr
      · exact (show t ≡ 7 [MOD 12] from hr).gcd_eq.trans (by decide)
      · exact (show t ≡ 11 [MOD 12] from hr).gcd_eq.trans (by decide)
    exact ⟨(hh.of_dvd_right (by decide : 6 ∣ 12)).symm,hh.symm⟩
  by_cases h : n%72 = 42 ∨ n%72 = 66
  · have he : n = 6*(n/6) := by omega
    have hm : (n/6)%12 = 7 ∨ (n/6)%12 = 11 := by omega
    exact he.symm ▸ mixed_lower mixed6 (hc _ hm).1 (by unfold Nat.ModEq;omega) hs hs'
  have he : n = 12*(n/12) := by omega
  have hm : (n/12)%12 = 7 ∨ (n/12)%12 = 11 := by omega
  exact he.symm ▸ mixed_lower mixed12 (hc _ hm).2 (by unfold Nat.ModEq;omega) hs hs'

end Detector
