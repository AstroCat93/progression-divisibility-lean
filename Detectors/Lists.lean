import Detectors.Frequencies

/-!
# Explicit short test lists

The lists depend on the reduced class, local prime and generator. They do
not depend on a requested precision or the weight. Each slot evaluates a
signed integer. A failed square condition contributes an empty list.
-/
namespace Detector
open Finset
variable {A B C U a o p z s Q f h u d t r w : ℕ}

inductive Slot where
  | fixed (h x t : ℕ)
  | pair (h x y : ℕ) (flip : Bool)
  | diag (h z : ℕ)
deriving DecidableEq, Repr

def Slot.eval (S : Slot) (s : ℕ) (R : Type*) [CommRing R] : R :=
  match S with
  | .fixed h x t => K s h (x:R) t
  | .pair h x y flip => P s h (x:R) (if flip then -(y:R) else (y:R))
  | .diag h z => F s h (z:R)

def Slot.value (S : Slot) (s : ℕ) := (S.eval s ℤ).natAbs

def Slot.width (S : Slot) :=
  match S with
  | .fixed h _ _ | .pair h _ _ _ => 2 * tau h
  | .diag h _ => tau h

def Slot.Valid (p : ℕ) (S : Slot) :=
  match S with
  | .fixed _ x _ => x.Coprime p
  | _ => True

def Pass (L : List Slot) (s Q : ℕ) := ∀ S ∈ L, S.eval s (ZMod Q) = 0

theorem Slot.dvd_value (S : Slot) :
    Q ∣ S.value s ↔ S.eval s (ZMod Q) = 0 := by
  have H : ((S.eval s ℤ:ℤ):ZMod Q) = S.eval s (ZMod Q) := by
    cases S with
    | pair h x y b => cases b <;> simp [Slot.eval,P,W]
    | _ => simp [Slot.eval,K,F,W]
  rw [Slot.value,← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,H]

theorem Slot.extend {S : Slot} (h : Slot.Valid p S)
    (H : ∀ i < S.width, S.eval (2*i+3) (ZMod (p^w)) = 0) :
    ∀ i, S.eval (2*i+3) (ZMod (p^w)) = 0 := by
  cases S with
  | fixed h' x t =>
    have hc : x.Coprime p := h
    exact K_weights _ ((ZMod.isUnit_iff_coprime _ _).mpr (hc.pow_right _)) H
  | pair h x y b => exact P_weights _ _ _ H
  | diag h x => exact F_weights _ _ H

def fixedList (U z t r : ℕ) : List Slot :=
  (List.range 6).flatMap fun i =>
    (List.range 4).map fun l => .fixed U (z^i) (t*r^l)

def freeList (h p z : ℕ) : List Slot :=
  ((List.range 4).flatMap fun l =>
    (List.range (l+1)).map fun i => Slot.pair h (z^i) (z^l) false) ++
  if p = 2 then
    (List.range 4).flatMap fun l =>
      (List.range l).map fun i => Slot.pair h (z^i) (z^l) true
  else []

def diagList (h t r : ℕ) : List Slot :=
  (List.range 3).map fun i => .diag h (t*r^i)

def roots (a o C : ℕ) :=
  (range a).filter fun z => o*(z*z) % a = C % a

def stepTwo (f : ℕ) := max 2 (f-1)

def attached (U a C f : ℕ) : List Slot :=
  if h : (roots a 1 C).Nonempty then diagList U ((roots a 1 C).min' h) (1+2^stepTwo f)
  else []

def detached (U a C j : ℕ) : List Slot :=
  if (roots a (2^j) C).Nonempty then
    (List.range 4).flatMap fun i => diagList (U*2^(j+2*i)) 1 5
  else []

def pairList (U C p z f d : ℕ) : List Slot :=
  if f = 0 then (List.range 4).flatMap fun i => freeList (U*p^(d+i)) p z
  else if p = 2 ∧ f = 1 then freeList U p z
  else fixedList U z (C % p^f) (1+p^f)

def squares (U a C p f d : ℕ) : List Slot :=
  if p = 2 then
    if f = 0 then detached U a C d ++ detached U a C (d+1)
    else attached U a C f
  else []

def slots (U a C p z f d : ℕ) := pairList U C p z f d ++ squares U a C p f d

theorem fixed_length : (fixedList U z t r).length = 24 := rfl
theorem diag_length : (diagList h t r).length = 3 := rfl

theorem free_length : (freeList h p z).length = if p = 2 then 16 else 10 := by
  unfold freeList
  split <;> rfl

theorem detached_length : (detached U a C d).length ≤ 12 := by
  unfold detached
  split
  · exact le_rfl
  · decide

theorem attached_length : (attached U a C f).length ≤ 3 := by
  unfold attached
  split
  · rw [diag_length]
  · decide

theorem pair_length : (pairList U C p z f d).length ≤ 64 := by
  unfold pairList
  split
  · rw [show List.range 4 = [0,1,2,3] by rfl]
    simp only [List.flatMap_cons,List.flatMap_nil,List.length_nil,List.length_append,free_length]
    split <;> decide
  · split
    · rw [free_length];split <;> decide
    · rw [fixed_length];decide

theorem slots_length : (slots U a C p z f d).length ≤ 88 := by
  rw [slots,List.length_append]
  refine Nat.add_le_add pair_length (show (squares U a C p f d).length ≤ 24 from ?_)
  unfold squares
  split
  · split
    · rw [List.length_append]
      exact Nat.add_le_add detached_length detached_length
    · exact le_trans attached_length (by decide)
  · decide


def WellFormed (p : ℕ) (L : List Slot) := ∀ S ∈ L, Slot.Valid p S

theorem valid_empty : WellFormed p [] := by simp [WellFormed]

theorem valid_append {L L' : List Slot} (h : WellFormed p L) (h' : WellFormed p L') :
    WellFormed p (L ++ L') := by
  intro S hs
  exact (List.mem_append.mp hs).elim (h S) (h' S)

theorem valid_flat {F : ℕ → List Slot} {l : List ℕ} (h : ∀ i, WellFormed p (F i)) :
    WellFormed p (l.flatMap F) := by
  intro S hs
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hs
  exact h i S hi

theorem valid_map {F : ℕ → Slot} {l : List ℕ} (h : ∀ i, Slot.Valid p (F i)) :
    WellFormed p (l.map F) := by
  intro S hs
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  exact h i

theorem valid_free : WellFormed p (freeList h p z) := by
  unfold freeList
  apply valid_append
  · exact valid_flat fun _ => valid_map fun _ => True.intro
  split
  · exact valid_flat fun _ => valid_map fun _ => True.intro
  · exact valid_empty

theorem valid_diag : WellFormed p (diagList h t r) :=
  valid_map fun _ => True.intro

theorem valid_detached : WellFormed p (detached U a C d) := by
  unfold detached
  split
  · exact valid_flat fun _ => valid_diag
  · exact valid_empty

theorem slots_valid (hz : z.Coprime p) : WellFormed p (slots U a C p z f d) := by
  apply valid_append
  · unfold pairList
    split
    · exact valid_flat fun _ => valid_free
    split
    · exact valid_free
    · exact valid_flat fun i => valid_map fun _ => hz.pow_left i
  unfold squares
  split
  · split
    · exact valid_append valid_detached valid_detached
    · unfold attached
      split
      · exact valid_diag
      · exact valid_empty
  exact valid_empty

theorem pass_append {L L' : List Slot} :
    Pass (L++L') s Q ↔ Pass L s Q ∧ Pass L' s Q := by
  simp only [Pass,List.mem_append,or_imp,forall_and]

theorem pass_flat {n : ℕ} {V : ℕ → List Slot} :
    Pass ((List.range n).flatMap V) s Q ↔ ∀ i < n, Pass (V i) s Q := by
  constructor
  · exact fun H i hi S hS => H S (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hS⟩)
  · intro H S hs
    obtain ⟨i,h,h'⟩ := List.mem_flatMap.mp hs
    exact H i (List.mem_range.mp h) S h'

theorem pass_map {n : ℕ} {V : ℕ → Slot} :
    Pass ((List.range n).map V) s Q ↔ ∀ i < n, (V i).eval s (ZMod Q) = 0 := by
  constructor
  · exact fun H i hi => H _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  · intro H S hs
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hs
    exact H _ (List.mem_range.mp h)

theorem pass_empty : Pass [] s Q := by simp [Pass]

theorem pass_fixed : Pass (fixedList U z t r) s Q ↔
    ∀ i < 6, ∀ l < 4, K s U ((z:ZMod Q)^i) ((t:ZMod Q)*r^l) = 0 := by
  simp only [fixedList,pass_flat,pass_map,Slot.eval,Nat.cast_mul,Nat.cast_pow]

theorem pass_free : Pass (freeList h p z) s Q ↔
    (∀ l < 4, ∀ i ≤ l, P s h ((z:ZMod Q)^i) (z^l) = 0) ∧
    (p = 2 → ∀ l < 4, ∀ i < l, P s h ((z:ZMod Q)^i) (-(z:ZMod Q)^l) = 0) := by
  unfold freeList
  rw [pass_append]
  split <;> rename_i h2 <;>
    simp only [pass_flat,pass_map,Slot.eval,Nat.cast_pow,Nat.lt_succ_iff,Bool.false_eq_true,
      if_false,if_true,h2,pass_empty,false_implies,true_implies,implies_true]

theorem pass_diag : Pass (diagList h t r) s Q ↔
    ∀ i < 3, F s h ((t:ZMod Q)*(r:ZMod Q)^i) = 0 := by
  simp only [diagList,pass_map,Slot.eval,Nat.cast_mul,Nat.cast_pow]

end Detector
