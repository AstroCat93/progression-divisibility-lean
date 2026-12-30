import Detectors.Bounds

/-!
# Theorem 5, finite allowed set

Two fixed parts that share a prime must agree at that prime. This yields
one finite multiple for all the fixed parts of the chain, with no need
to identify a starting time for stabilization of each input order.
-/
namespace Detector
open Finset

structure Progression where
  step : ℕ
  shift : ℤ
  pos : 0 < step

def Refines (q p : Progression) := p.step ∣ q.step ∧ q.shift ≡ p.shift [ZMOD (p.step:ℤ)]

def Uses (S : Set ℕ) (p : Progression) := ∀ r : ℕ, r.Prime → r ∣ p.step → r ∈ S

def Nested (F : ℕ → Progression) := ∀ i, Refines (F (i+1)) (F i)

def Stable (f : ℕ → ℕ) := ∃ i, ∀ j, i ≤ j → f i = f j

variable {P Q R : Progression} {S : Set ℕ} {F : ℕ → Progression}
  {X i j n s U a L C : ℕ}

theorem Refines.refl (P : Progression) : Refines P P := ⟨dvd_refl _,Int.ModEq.refl _⟩

theorem Refines.trans (h : Refines R Q) (h' : Refines Q P) : Refines R P :=
  ⟨h'.1.trans h.1,(h.2.of_dvd (Int.natCast_dvd_natCast.mpr h'.1)).trans h'.2⟩

theorem Refines.tail (h : Refines Q P) (d : ℤ)
    (hn : Tail Q.step (Q.shift+d) X n) : Tail P.step (P.shift+d) X n :=
  ⟨hn.1,hn.2.1,(hn.2.2.of_dvd (Int.natCast_dvd_natCast.mpr h.1)).trans (h.2.add_right d)⟩

theorem Refines.tail_base (h : Refines Q P)
    (hn : Tail Q.step Q.shift X n) : Tail P.step P.shift X n := by
  simpa using h.tail 0 (X := X) (n := n) (by simpa using hn)

theorem Refines.g_dvd (h : Refines Q P) (hs : Odd s) (X : ℕ) :
    g s P.step P.shift X ∣ g s Q.step Q.shift X :=
  (dvd_g_iff Q.pos hs).mpr fun _ hn =>
    (dvd_g_iff P.pos hs).mp (dvd_refl _) _ (h.tail_base hn)

theorem Refines.joint_dvd (h : Refines Q P) (d : ℤ) (X : ℕ) :
    joint P.step (P.shift+d) X ∣ joint Q.step (Q.shift+d) X := by
  apply (dvd_joint_iff Q.pos).mpr
  intro s hs
  apply (dvd_g_iff Q.pos hs).mpr
  intro n hn
  exact (dvd_g_iff P.pos hs).mp (joint_dvd_g P.pos hs) n (h.tail d hn)

theorem Nested.later (h : Nested F) (hij : i ≤ j) : Refines (F j) (F i) := by
  induction j, hij using Nat.le_induction with
  | base => exact Refines.refl _
  | succ j _ ih => exact (h j).trans ih

theorem Nested.intersect (h : Nested F) (i j : ℕ) :
    ∃ n, Tail (F i).step (F i).shift 0 n ∧ Tail (F j).step (F j).shift 0 n := by
  obtain ⟨d,e,_,_,hn⟩ := tail_factor (F (max i j)).pos (F (max i j)).shift 0
  exact ⟨_,(h.later (le_max_left _ _)).tail_base hn,(h.later (le_max_right _ _)).tail_base hn⟩

theorem Reduced.force {A : ℕ} {B : ℤ} (H : Reduced A B U a L C) (hn : Tail A B X n) :
    U ∣ n := by
  obtain ⟨_,m,_,he,_⟩ := H.index.mp hn
  exact ⟨m,he⟩

theorem Reduced.strip {A p e : ℕ} {B : ℤ} (H : Reduced A B U a L C)
    (hn : Tail A B X n) (hp : p.Prime) (hd : p ∣ U) (he : p^e ∣ n) :
    p^e ∣ U := by
  obtain ⟨_,m,_,rfl,hc,_⟩ := H.index.mp hn
  have hm : m.Coprime a := hc.gcd_eq.trans H.cop
  have hmp := Nat.Coprime.of_dvd_right (H.fixed _ hp hd) hm
  exact (hmp.symm.pow_left e).dvd_of_dvd_mul_right he

theorem Nested.common_multiple (h : Nested F) (hf : S.Finite) (ha : ∀ i, Uses S (F i))
    (u a l c : ℕ → ℕ) (hr : ∀ i, Reduced (F i).step (F i).shift (u i) (a i) (l i) (c i)) :
    ∃ M : ℕ, 0 < M ∧ ∀ i, u i ∣ M := by
  classical
  have hh (p : ℕ) : ∃ j, (∃ i, p ∣ u i) → p ∣ u j := by
    by_cases he : ∃ i, p ∣ u i
    · obtain ⟨i,hp⟩ := he; exact ⟨i,fun _ => hp⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose j hj using hh
  refine ⟨∏ p ∈ hf.toFinset, u (j p),prod_pos (fun _ _ => (hr _).up),?_⟩
  intro i
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases h0 : e = 0
  · simp [h0]
  have hpi := (dvd_pow (dvd_refl p) h0).trans hd
  have hm : p ∈ hf.toFinset := hf.mem_toFinset.mpr
    (ha i p hp (hpi.trans (show u i ∣ (F i).step from ⟨_,(hr i).step⟩)))
  obtain ⟨n,hn,hn'⟩ := h.intersect i (j p)
  have hdn := hd.trans ((hr i).force hn)
  exact ((hr (j p)).strip hn' hp (hj p ⟨i,hpi⟩) hdn).trans
    (dvd_prod_of_mem (fun r => u (j r)) hm)

theorem stable_by_bound {f : ℕ → ℕ} (hf : ∀ i, 0 < f i)
    (hm : ∀ i j, i ≤ j → f i ∣ f j) (hb : ∃ M : ℕ, ∀ i, f i ≤ M) : Stable f := by
  obtain ⟨M,hM⟩ := hb
  have hB : BddAbove (Set.range f) := ⟨M,by rintro _ ⟨i,rfl⟩; exact hM i⟩
  obtain ⟨i,hi⟩ := Nat.sSup_mem (Set.range_nonempty f) hB
  refine ⟨i,fun j hij => le_antisymm (Nat.le_of_dvd (hf j) (hm _ _ hij)) ?_⟩
  rw [hi]
  exact le_csSup hB (Set.mem_range_self _)

theorem finite_nesting (hf : S.Finite) (h : Nested F) (ha : ∀ i, Uses S (F i)) (X : ℕ) :
    (∀ k : ℕ, 6 ≤ k → Even k → Stable (fun i => G k (F i).step (F i).shift X)) ∧
      Stable (fun i => joint (F i).step (F i).shift X) := by
  choose u a l c hr using (fun i => exists_reduced (F i).pos (F i).shift)
  obtain ⟨M,hM,hm⟩ := h.common_multiple hf ha u a l c hr
  have hb (s : ℕ) (hs : Odd s) (i : ℕ) : g s (F i).step (F i).shift X ≤
      M.divisors.sup (globalBound s) := by
    exact (Nat.le_of_dvd (global_pos (hr i).up hs) (global_dvd (hr i) hs X)).trans
      (Finset.le_sup (f := globalBound s) (Nat.mem_divisors.mpr ⟨hm i,hM.ne'⟩))
  constructor
  · intro k hk he
    have hs := weight_odd he hk
    exact stable_by_bound (fun i => g_pos (F i).pos hs _ _)
      (fun _ _ hij => (h.later hij).g_dvd hs X) ⟨_,hb _ hs⟩
  · apply stable_by_bound (fun i => joint_pos (F i).pos _ _)
    · intro i j hij
      simpa using (h.later hij).joint_dvd 0 X
    · exact ⟨_,fun i => (Nat.le_of_dvd (g_pos (F i).pos odd_one _ _)
        (joint_dvd_g (F i).pos odd_one)).trans (hb 1 odd_one i)⟩

end Detector
