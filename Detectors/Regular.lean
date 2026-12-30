import Detectors.PureSmall
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Regular unit arguments

Two consecutive powers avoiding the excluded squares replace a polynomial
root count at large primes.
-/
namespace Detector

variable {p x z t i j s : ℕ}

structure Regular (p t x : ℕ) : Prop where
  unit : x.Coprime p
  first : (x:ZMod p)^2 ≠ 1
  second : (x:ZMod p)^2 ≠ (t:ZMod p)^2

theorem Generator.separate (H : Generator p z) (h2 : p ≠ 2)
    (h : i < j) (hj : 2*j < p-1) : (↑(z^i:ℕ):ZMod p)^2 ≠ (↑(z^j:ℕ):ZMod p)^2 := by
  intro he
  rw [← Nat.cast_pow,← Nat.cast_pow,← pow_mul,← pow_mul,mul_comm i,mul_comm j,
    ZMod.natCast_eq_natCast_iff] at he
  have hi : 2*i < p-1 := by omega
  have hh : (⟨2*i,hi⟩:Fin (p-1)) = ⟨2*j,hj⟩ := orbit_inj H.cop (H.period h2) he
  have := congrArg Fin.val hh
  simp only [Fin.val_mk] at this
  omega

theorem Generator.regular (H : Generator p z) (h2 : p ≠ 2)
    (hi : 0 < i) (hj : 2*i < p-1) (ht : (↑(z^i:ℕ):ZMod p)^2 ≠ (t:ZMod p)^2) :
    Regular p t (z^i) := by
  refine ⟨H.cop.pow_left _,?_,ht⟩
  simpa only [pow_zero,Nat.cast_one,one_pow] using (H.separate h2 hi hj).symm

theorem exists_regular (hp : p.Prime) (hl : 7 ≤ p) (t : ℕ) : ∃ x, Regular p t x := by
  obtain ⟨z,hz⟩ := generator_exists hp
  by_cases h : (↑(z^1:ℕ):ZMod p)^2 = (t:ZMod p)^2
  · refine ⟨z^2,hz.regular (by omega) (by decide) (by omega) ?_⟩
    exact fun he => hz.separate (by omega) (by decide : 1 < 2) (by omega) (h.trans he.symm)
  exact ⟨z^1,hz.regular (by omega) (by decide) (by omega) h⟩

theorem adjacent_regular (hl : 11 ≤ p) (hz : Generator p z) (t : ℕ) :
    ∃ x, Regular p t x ∧ Regular p t (x*z) := by
  have h2 : p ≠ 2 := by omega
  by_cases h : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → (↑(z^i:ℕ):ZMod p)^2 ≠ (t:ZMod p)^2
  · refine ⟨z^1,hz.regular h2 (by decide) (by omega) (h 1 le_rfl (by decide)),?_⟩
    rw [← pow_succ]
    exact hz.regular h2 (by decide) (by omega) (h 2 (by decide) le_rfl)
  push_neg at h
  obtain ⟨i,hi,hj,he⟩ := h
  have hh (j : ℕ) (hj' : 3 ≤ j) (hh : j ≤ 4) : Regular p t (z^j) :=
    hz.regular h2 (by omega) (by omega) fun h =>
      hz.separate h2 (show i < j by omega) (by omega) (he.trans h.symm)
  refine ⟨z^3,hh 3 le_rfl (by decide),?_⟩
  rw [← pow_succ]
  exact hh 4 (by decide) le_rfl

theorem Regular.order (H : Regular p t x) (hpr : p.Prime) :
    Tight p 0 (((x:ℤ)^2-1)*((t:ℤ)^2-(x:ℤ)^2)) := by
  apply Tight.mul (e:=0) (d:=0) hpr
  · rw [tight_zero,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,
      Int.cast_natCast,Int.cast_one,sub_eq_zero]
    exact H.first
  · rw [tight_zero,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,
      Int.cast_pow,Int.cast_natCast,Int.cast_natCast,sub_eq_zero]
    exact H.second.symm

theorem Regular.exact_pair (H : Regular p t x) (hp : p.Prime) {e : ℕ}
    (hh : Tight p e (↑((x^2)^s+t^s:ℕ))) :
    Tight p e (K s 1 (x:ℤ) t) := by
  rw [K_unit]
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow] at hh
  simpa only [zero_add] using Tight.mul hp (H.order hp) hh

theorem nonresonant (hp : p.Prime) (hl : 11 ≤ p) (hn : ¬p-1 ∣ 2*s) (t : ℕ) :
    BestRow s 1 p t 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := generator_exists hp
  obtain ⟨x,hx,hx'⟩ := adjacent_regular hl hz t
  have he : ∃ u, Regular p t u ∧ ¬p ∣ (u^2)^s+t^s := by
    by_contra! h
    have h1 := h x hx
    have h2 := h (x*z) hx'
    rw [← cast_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow] at h1 h2
    rw [Nat.cast_mul,mul_pow,mul_pow] at h2
    have hne := ((ZMod.isUnit_iff_coprime x p).mpr hx.unit).ne_zero
    have h3 : (z:ZMod p)^(2*s) = 1 := by
      rw [pow_mul]
      exact mul_left_cancel₀ (pow_ne_zero s (pow_ne_zero 2 hne))
        ((add_right_cancel (h2.trans h1.symm)).trans (mul_one _).symm)
    rw [← Nat.cast_pow,← Nat.cast_one (R:=ZMod p),ZMod.natCast_eq_natCast_iff,hz.period (by omega)] at h3
    exact hn h3
  obtain ⟨u,hu,hn⟩ := he
  have ht : Tight p 0 (↑((u^2)^s+t^s:ℕ)) := by rw [tight_zero,Int.natCast_dvd_natCast];exact hn
  exact best_by_point (fun _ _ => by rw [Depth,pow_zero];exact one_dvd _)
    ⟨u,hu.unit,(hu.exact_pair hp ht).hi⟩

end Detector
