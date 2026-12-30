import Detectors.Diagonals

/-!
# The three lists are necessary and sufficient at every precision
-/
namespace Detector
variable {A a C U L p z f r h t d w s X e r' : ℕ} {B : ℤ}

theorem combine_tests (hp : p.Prime)
    (H : ∀ x y : ℕ, x.Coprime (a*p^w) → y.Coprime (a*p^w) →
      t*(x*y) ≡ C [MOD a] → P s h (x:ZMod (p^w)) y = 0)
    (D : p = 2 → ∀ z : ℕ, z.Coprime (a*p^w) → t*(z*z) ≡ C [MOD a] →
      F s h (z:ZMod (p^w)) = 0) : Tests s h a t C (p^w) := by
  by_cases h2 : p = 2
  · exact ⟨H,D h2⟩
  exact Tests.of_odd ((hp.odd_of_ne_two h2).pow) H

theorem unit_part {x : ℕ} (hw : 0 < w) (hx : x.Coprime (a*p^w)) : x.Coprime p :=
  Nat.Coprime.of_dvd_right (dvd_mul_of_dvd_right (dvd_pow (dvd_refl _) hw.ne') _) hx

theorem free_slots (H : Reduced A B U a L C) (hp : p.Prime)
    (hl : Part p a 0 r) (hz : Generator p z) (hs : Odd s) (hw : 0 < w) :
    AllTests U a C p d s w ↔ Pass (slots U a C p z 0 d) s (p^w) := by
  have hn := hl.zero hp
  have hu := hp.coprime_iff_not_dvd.mpr hn
  unfold slots pairList
  rw [if_pos rfl,pass_append,pass_flat]
  constructor
  · intro ht
    refine ⟨fun i _ => ?_,?_⟩
    · exact ((ht (d+i) ⟨by omega,fun h => (hn h).elim⟩).free hp H.ap hn
        (hu.pow_left _) H.cop).pass hp hz.cop
    unfold squares
    split
    · rename_i h2
      subst p
      rw [if_pos rfl,pass_append]
      exact ⟨ht.detached H.ap hl H.cop le_rfl,ht.detached H.ap hl H.cop (by omega)⟩
    exact pass_empty
  rintro ⟨hh,hsq⟩ j hj
  apply combine_tests hp
  · intro x y hx hy _
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj.1
    exact P_indices hp (H.fixed.coprime hu) _ _
      (fun l hl => (pass_free_iff hp hz hs).mp (hh l hl) x y (unit_part hw hx) (unit_part hw hy)) i
  · rintro rfl x hx he
    exact detached_full H.ap (H.fixed.coprime hu) hu.symm hs hsq (unit_part hw hx) hj.1 he

theorem bound_slots (H : Reduced A B U a L C) (hp : p.Prime)
    (hl : Part p a f r) (hf : 0 < f) (hz : Generator p z) (hs : Odd s) (hw : 0 < w) :
    Tests s U a 1 C (p^w) ↔ Pass (slots U a C p z f d) s (p^w) := by
  unfold slots pairList squares
  rw [if_neg hf.ne',if_neg hf.ne',pass_append]
  constructor
  · intro ht
    constructor
    · split
      · rename_i h2
        obtain ⟨rfl,rfl⟩ := h2
        exact (ht.free_two H.ap hl H.cop).pass hp hz.cop
      exact ht.fixed hp H.ap hl H.cop hf hz.cop
    · split
      · rename_i h2
        subst p
        exact ht.attached hl hf H.cop
      exact pass_empty
  rintro ⟨hh,hsq⟩
  apply combine_tests hp
  · intro x y hx hy he
    split at hh
    · exact (pass_free_iff hp hz hs).mp hh x y (unit_part hw hx) (unit_part hw hy)
    · rename_i h2
      rw [one_mul] at he
      exact fixed_pair hp hl H.cop hf (fun h => by omega) hz hh (unit_part hw hx) he
  · rintro rfl x _ he
    rw [if_pos rfl] at hsq
    exact attached_diag hl H.ap hf H.cop hs hsq he

theorem pass_trivial (V : List Slot) (s : ℕ) : Pass V s 1 :=
  fun _ _ => Subsingleton.elim _ _

theorem finite_local (H : Reduced A B U a L C) (hp : p.Prime)
    (hl : Part p a f r) (hd : Part p L d r') (hz : Generator p z) (hs : Odd s) :
    Vanish s A B X (p^w) ↔ Pass (slots U a C p z f d) s (p^w) := by
  by_cases hw : w = 0
  · rw [hw,pow_zero]
    exact iff_of_true (fun _ _ => one_dvd _) (pass_trivial _ _)
  have hw' := Nat.pos_of_ne_zero hw
  rw [local_test H hp hd]
  by_cases hf : f = 0
  · subst f;exact free_slots H hp hl hz hs hw'
  have hf' := Nat.pos_of_ne_zero hf
  rw [← bound_slots H hp hl hf' hz hs hw']
  have hd0 : d = 0 := by
    by_contra h
    exact hp.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left (hd.pos_dvd (Nat.pos_of_ne_zero h)) H.la) (hl.pos_dvd hf')
  constructor
  · intro ht
    simpa using ht 0 ⟨hd0.le,fun _ => rfl⟩
  · intro ht j hj
    simpa [hj.2 (hl.pos_dvd hf')] using ht

theorem g_slots (H : Reduced A B U a L C) (hp : p.Prime)
    (hl : Part p a f r) (hd : Part p L d r') (hz : Generator p z) (hs : Odd s) :
    p^e ∣ g s A B X ↔ Pass (slots U a C p z f d) s (p^(cost p s+e)) :=
  (g_pp H.pos hp hs).trans (finite_local H hp hl hd hz hs)

def JointPass (V : List Slot) (p e : ℕ) :=
  Pass V 1 (p^(cost p 1 + e)) ∧
    ∀ S ∈ V, ∀ i < S.width, S.eval (2*i+3) (ZMod (p^(cost p 3+e))) = 0

theorem joint_slots (H : Reduced A B U a L C) (hp : p.Prime)
    (hl : Part p a f r) (hd : Part p L d r') (hz : Generator p z) :
    p^e ∣ joint A B X ↔ JointPass (slots U a C p z f d) p e := by
  have hc (i : ℕ) : cost p (2*i+3) = cost p 3 := by
    simp [cost,den,show 2*i+3 ≠ 1 by omega]
  rw [dvd_joint_iff H.pos]
  constructor
  · intro h
    refine ⟨(g_slots H hp hl hd hz odd_one).mp (h 1 odd_one),fun S hS i _ => ?_⟩
    have ho : Odd (2*i+3) := ⟨i+1,by omega⟩
    have hh := (g_slots H hp hl hd hz ho).mp (h _ ho)
    rw [hc] at hh
    exact hh S hS
  · rintro ⟨h1,hh⟩ s hs
    rw [g_slots H hp hl hd hz hs]
    by_cases h : s = 1
    · subst s;exact h1
    obtain ⟨i,rfl⟩ : ∃ i, s = 2*i+3 := by
      obtain ⟨i,hi⟩ := hs
      exact ⟨i-1,by omega⟩
    rw [hc]
    exact fun S hS => Slot.extend (slots_valid hz.cop S hS) (hh S hS) i

end Detector
