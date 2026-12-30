import Detectors.JDiag

/-!
# Proposition 1. Six fixed-product values for nonunits at two

All valuations are clipped at the precisions appearing in the minimum.
This keeps the expression finite even when a tested value is zero.
-/
namespace Detector
open Finset
variable {s v f w C X : ℕ} {B : ℤ}

/-- The smaller of the fixed-product pair order and the ceiling f+omega. -/
def fixedSix (s v f C : ℕ) :=
  (range 6).inf' (show (range 6).Nonempty from ⟨0,by simp⟩) fun i =>
    clip 2 (f+omegaTwo C) (K s (2^v) ((5:ℤ)^i) C)

theorem gen2 : Generator 2 5 :=
  ⟨by decide,by decide,fun _ => rfl,fun h => False.elim (h rfl),fun h => False.elim (h rfl)⟩

theorem fixedSix_iff :
    w ≤ fixedSix s v f C ↔ w ≤ f+omegaTwo C ∧ Row s (2^v) 2 w C := by
  rw [fixedSix,le_inf'_iff,row_generator Nat.prime_two gen2]
  simp only [mem_range,clip_iff]
  exact ⟨fun h => ⟨(h 0 (by decide)).1,fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1,h.2 i hi⟩⟩

def fixedOrder (s v f C : ℕ) :=
  if C ≡ 1 [MOD 8] then min (fixedSix s v f C) (clip 2 f ((coeffs s (2^v)).J C))
  else fixedSix s v f C

theorem fixedOrder_iff (hv : 0 < v) (hf : 3 ≤ f) (hc : C.Coprime 2) (ho : Odd s) :
    Tests s (2^v) (2^f) 1 C (2^w) ↔ w ≤ fixedOrder s v f C := by
  rw [tests_rows_diag Nat.prime_two (by omega) hc, rows_clipped hv hf hc ho,← fixedSix_iff]
  change w ≤ fixedSix s v f C ∧ SquaresAt s v w f C ↔ _
  rw [fixedOrder]
  split
  · rename_i h
    rw [squares_clipped hv ho.pos hf h,le_min_iff]
  rename_i h
  exact ⟨And.left,fun he => ⟨he,no_diag hf h⟩⟩

theorem tests_lifts (hf : 0 < f) (hl : f ≤ 3) (hc : C.Coprime 2) :
    Tests s (2^v) (2^f) 1 C (2^w) ↔
      ∀ t ∈ compatibleReps C f 3, Tests s (2^v) (2^3) 1 t (2^w) := by
  have he (t : ℕ) (ht : t ∈ compatibleReps C f 3) : t ≡ C [MOD 2^f] := by
    have h := (reps_mem.mp ht).2
    rwa [min_eq_right hl] at h
  rw [tests_rows_diag Nat.prime_two hf hc]
  constructor
  · rintro ⟨H,J⟩ t ht
    rw [tests_rows_diag Nat.prime_two (by decide) (class_unit hf hc (he t ht))]
    exact ⟨fun a ha => H _ ((ha.of_dvd (pow_dvd_pow _ hl)).trans (he t ht)),
      fun z hz ha => J z hz ((ha.of_dvd (pow_dvd_pow _ hl)).trans (he t ht))⟩
  · intro H
    have h (t : ℕ) (ht : t ≡ C [MOD 2^f]) :=
      (tests_rows_diag Nat.prime_two (by decide : 0 < 3)
        (class_unit hf hc (he _ (reps_of_cong ht 3)))).mp (H _ (reps_of_cong ht 3))
    exact ⟨fun t ht => (h t ht).1 _ (Nat.ModEq.symm (Nat.mod_mod _ _)),
      fun z hz he' => (h _ he').2 z hz (Nat.ModEq.symm (Nat.mod_mod _ _))⟩

def dyadicOrder (s v f C : ℕ) :=
  if 3 ≤ f then fixedOrder s v f C else
    (compatibleReps C f 3).inf' (reps_nonempty C f 3) (fixedOrder s v 3)

theorem dyadicOrder_iff (hv : 0 < v) (hf : 0 < f) (hc : C.Coprime 2) (ho : Odd s) :
    Tests s (2^v) (2^f) 1 C (2^w) ↔ w ≤ dyadicOrder s v f C := by
  unfold dyadicOrder
  split
  · rename_i hl;exact fixedOrder_iff hv hl hc ho
  rename_i hl
  rw [tests_lifts hf (by omega) hc,le_inf'_iff]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  have he := (reps_mem.mp ht).2
  rw [min_eq_right (by omega : f ≤ 3)] at he
  exact fixedOrder_iff hv le_rfl (class_unit hf hc he) ho

theorem nonunit_two (hv : 0 < v) (hf : 0 < f) (hc : C.Coprime 2)
    (hb : ((2^v*C:ℕ):ℤ) ≡ B [ZMOD ((2^(v+f):ℕ):ℤ)]) (ho : Odd s) (X : ℕ) :
    padicValNat 2 (g s (2^(v+f)) B X) = dyadicOrder s v f C - cost 2 s :=
  pure_order_of_tests Nat.prime_two hf hc hb ho (fun _ => dyadicOrder_iff hv hf hc ho) X

/-- All local formulas at a pure step in one expression.
The input v is the order of the shift, and C is its stripped residue. -/
def pureOrder (p s v f C : ℕ) : ℕ :=
  if v = 0 then unitOrder p s f C
  else if p = 2 then dyadicOrder s v f C - cost 2 s
  else oddOrder p s v f C

theorem pure_formula {p k : ℕ} (hp : p.Prime) (hk : Even k) (h6 : 6 ≤ k)
    (hf : 0 < f) (hc : C.Coprime p)
    (hb : ((p^v*C:ℕ):ℤ) ≡ B [ZMOD ((p^(v+f):ℕ):ℤ)]) (X : ℕ) :
    E p k (p^(v+f)) B X = pureOrder p (k-5) v f C := by
  have hs := weight_odd hk h6
  unfold pureOrder
  split
  · subst v
    simp only [zero_add,pow_zero,one_mul] at hb ⊢
    exact unit_formula hp hf hc hb hs X
  rename_i hv
  split
  · subst p;exact nonunit_two (by omega) hf hc hb hs X
  rename_i h2
  exact nonunit_odd hp h2 (by omega) hf hc hb hs X

theorem stripped_shift {p : ℕ} (hp : p.Prime) (hf : 0 < f) (hc : C.Coprime p)
    (hb : ((p^v*C:ℕ):ℤ) ≡ B [ZMOD ((p^(v+f):ℕ):ℤ)]) :
    padicValNat p B.natAbs = v ∧ (C:ℤ) ≡ B/(p:ℤ)^v [ZMOD (p:ℤ)^f] := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at hb
  have h := Tight.mul hp (tight_power hp v) (tight_cop hp hc)
  rw [add_zero] at h
  have hh := h.congr hb (by omega)
  refine ⟨(tight_iff hp hh.ne).mp hh,?_⟩
  rw [Int.modEq_iff_dvd]
  apply (tight_power hp v).remove hp
  rw [mul_sub,Int.mul_ediv_cancel' hh.lo]
  exact Int.modEq_iff_dvd.mp hb

theorem pure_signed {p k α : ℕ} (hp : p.Prime) (hk : Even k) (h6 : 6 ≤ k)
    (hb : ¬ ((p^α:ℕ):ℤ) ∣ B) (X : ℕ) :
    ∃ v f C : ℕ, α = v+f ∧ 0 < f ∧ C.Coprime p ∧ padicValNat p B.natAbs = v ∧
      (C:ℤ) ≡ B/(p:ℤ)^v [ZMOD (p:ℤ)^f] ∧ E p k (p^α) B X = pureOrder p (k-5) v f C := by
  obtain ⟨v,f,C,rfl,hf,hc,he⟩ := pure_parts hp hb
  obtain ⟨hv,ht⟩ := stripped_shift hp hf hc he
  exact ⟨v,f,C,rfl,hf,hc,hv,ht,pure_formula hp hk h6 hf hc he X⟩

end Detector
