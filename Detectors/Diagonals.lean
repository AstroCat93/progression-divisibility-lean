import Detectors.RootCosets

/-!
# The two square lists at two
-/
namespace Detector
open Finset
variable {A a C U f r h t d w o s x y j z : ℕ}

theorem Tests.attached (H : Tests s U a 1 C (2^w)) (hl : Part 2 a f r)
    (hf : 0 < f) (hc : C.Coprime a) :
    Pass (Detector.attached U a C f) s (2^w) := by
  unfold Detector.attached
  split
  · rename_i hn
    let u := (roots a 1 C).min' hn
    have hu : 1*(u*u) ≡ C [MOD a] := (root_mem.mp (min'_mem _ hn)).2
    have hu' := Nat.Coprime.of_dvd_right (hl.pos_dvd hf) (root_cop hc hu)
    have hq := principal_one_add Nat.prime_two (show 0 < stepTwo f by unfold stepTwo;omega)
      (fun _ => le_max_left _ _)
    apply pass_diag.mpr
    intro i _
    have he : 1*(u*(1+2^stepTwo f)^i * (u*(1+2^stepTwo f)^i)) ≡ C [MOD 2^f] := by
      rw [show 1*(u*(1+2^stepTwo f)^i * (u*(1+2^stepTwo f)^i)) =
        (1*(u*u))*((1+2^stepTwo f)^i*(1+2^stepTwo f)^i) by ring]
      simpa only [mul_one] using (hu.of_dvd hl.dvd).mul (step_square f i)
    simpa only [Nat.cast_mul,Nat.cast_pow] using H.diag_at hl hc hu
      (hu'.mul ((hq.cop Nat.prime_two).pow_left i)) he
  · exact pass_empty

theorem attached_diag (hl : Part 2 a f r) (ha : 0 < a) (hf : 0 < f)
    (hc : C.Coprime a) (hs : Odd s) (H : Pass (attached U a C f) s (2^w))
    (he : 1*(z*z) ≡ C [MOD a]) : F s U (z:ZMod (2^w)) = 0 := by
  have hn := (roots_iff ha).mpr ⟨z,he⟩
  rw [attached,dif_pos hn,pass_diag] at H
  let u := (roots a 1 C).min' hn
  have hu : 1*(u*u) ≡ C [MOD a] := (root_mem.mp (min'_mem _ hn)).2
  have hu' := Nat.Coprime.of_dvd_right (hl.pos_dvd hf) (root_cop hc hu)
  have hz := Nat.Coprime.of_dvd_right (hl.pos_dvd hf) (root_cop hc he)
  have he' := (he.trans hu.symm).of_dvd hl.dvd
  rw [one_mul,one_mul] at he'
  have hq := principal_one_add Nat.prime_two (show 0 < stepTwo f by unfold stepTwo;omega)
    (fun _ => le_max_left _ _)
  obtain ⟨i,hi⟩ := signed_translate hq w hu' (root_cosets hz hu' he')
  rcases hi with hi|hi
  · rw [hi]
    exact F_x H i
  · rw [hi,F_neg hs,F_x H i,neg_zero]

def AllTests (U a C p d s w : ℕ) :=
  ∀ j, Admissible p a d j → Tests s (U*p^j) a (p^j) C (p^w)

theorem AllTests.detached (H : AllTests U a C 2 d s w)
    (ha : 0 < a) (hl : Part 2 a 0 r) (hc : C.Coprime a) (hj : d ≤ j) :
    Pass (Detector.detached U a C j) s (2^w) := by
  have hu := (Nat.prime_two.coprime_iff_not_dvd.mpr (hl.zero Nat.prime_two)).symm
  unfold Detector.detached
  split
  · rename_i hn
    apply pass_flat.mpr
    intro i _
    obtain ⟨z,hz⟩ := (roots_iff ha).mp ((root_parity ha hu i).mpr hn)
    have ht := H (j+2*i) ⟨by omega,fun h => (hl.zero Nat.prime_two h).elim⟩
    apply pass_diag.mpr
    intro k _
    have he : 2^(j+2*i)*(5^k*5^k) ≡ C [MOD 2^0] := Nat.modEq_one
    simpa only [Nat.cast_one,one_mul,Nat.cast_pow] using ht.diag_at hl hc hz
      ((by decide : Nat.Coprime 5 2).pow_left k) he
  · exact pass_empty

theorem detached_diag (ha : 0 < a) (hu : U.Coprime 2) (ha2 : a.Coprime 2)
    (hs : Odd s) (H : Pass (detached U a C j) s (2^w)) (hz : z.Coprime 2)
    (i : ℕ) (he : 2^(j+2*i)*(z*z) ≡ C [MOD a]) :
    F s (U*2^(j+2*i)) (z:ZMod (2^w)) = 0 := by
  have hr := (root_parity ha ha2 i).mp ((roots_iff ha).mpr ⟨z,he⟩)
  rw [detached,if_pos hr,pass_flat] at H
  have ho : z ≡ 1 [MOD 2^2] ∨ z+1 ≡ 0 [MOD 2^2] := by
    have hd := Nat.prime_two.coprime_iff_not_dvd.mp hz.symm
    unfold Nat.ModEq
    omega
  obtain ⟨l,hl⟩ := signed_translate (principal_one_add Nat.prime_two
    (by decide : 0 < 2) (fun _ => le_rfl)) w (Nat.coprime_one_left 2) ho
  apply F_indices Nat.prime_two hu _ _ i
  intro k hk
  have hh := F_x (pass_diag.mp (H k hk)) l
  rcases hl with hl|hl
  · rw [hl]
    exact hh
  · rw [hl,F_neg hs,neg_eq_zero]
    exact hh

theorem detached_full (ha : 0 < a) (hu : U.Coprime 2) (ha2 : a.Coprime 2)
    (hs : Odd s) (H : Pass (squares U a C 2 0 d) s (2^w)) (hz : z.Coprime 2)
    (hj : d ≤ j) (he : 2^j*(z*z) ≡ C [MOD a]) :
    F s (U*2^j) (z:ZMod (2^w)) = 0 := by
  rw [squares,if_pos rfl,if_pos rfl,pass_append] at H
  have hh : j = d + 2*((j-d)/2) ∨ j = d+1 + 2*((j-d)/2) := by omega
  rcases hh with hh|hh
  · rw [hh] at he ⊢
    exact detached_diag ha hu ha2 hs H.1 hz _ he
  · rw [hh] at he ⊢
    exact detached_diag ha hu ha2 hs H.2 hz _ he

end Detector
