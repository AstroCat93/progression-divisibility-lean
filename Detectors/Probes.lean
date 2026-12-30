import Detectors.Differences
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Necessity of both tests

Dirichlet's theorem is supplied by mathlib. No hypothesis of unproved
primality or infinitude of a special prime family is used.
-/
namespace Detector

variable {s h x a o C Q : ℕ}

theorem probe_prime (hh : 0 < h) (ha : 0 < a) (hQ : 0 < Q) (hx : x.Coprime (a*Q))
    (N : ℕ) : ∃ l : ℕ, l.Prime ∧ N < l ∧ h.Coprime l ∧ l.Coprime (a*Q) ∧
      l ≡ x [MOD a] ∧ (l : ZMod Q) = x := by
  have hL := mul_pos ha hQ
  letI : NeZero (a*Q) := ⟨hL.ne'⟩
  obtain ⟨l,hl,hp,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime _ _).mpr hx) (N+h+a*Q)
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  refine ⟨l,hp,by omega, ?_, ?_, hm.of_dvd (dvd_mul_right a Q),
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm.of_dvd (dvd_mul_left Q a))⟩
  · exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd hh d; omega)).symm
  · exact hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd hL d; omega)

theorem tests_necessary (hh : 0 < h) (ha : 0 < a) (hQ : 0 < Q)
    (H : ∀ t : ℕ, 0 < t → t.Coprime (a*Q) → o*t ≡ C [MOD a] → Q ∣ num s (h*t)) :
    Tests s h a o C Q := by
  have single (x : ℕ) (hx : x.Coprime (a*Q)) (he : o*x ≡ C [MOD a]) :
      W s h (x : ZMod Q) 1 + W s h 1 (x : ZMod Q) = 0 := by
    obtain ⟨l,hp,_,hc,hd,hm,hl⟩ := probe_prime hh ha hQ hx 0
    have t := (cast_zero_iff _ _).mpr (H l hp.pos hd ((hm.mul_left o).trans he))
    rwa [num_prime s hp hc,hl] at t
  constructor
  · intro x y hx hy he
    obtain ⟨l,hp,_,hc,hd,hm,hl⟩ := probe_prime hh ha hQ hx 0
    obtain ⟨r,hr,hlr,hc',hd',hm',hr'⟩ := probe_prime hh ha hQ hy l
    have t := (cast_zero_iff _ _).mpr (H (l*r) (mul_pos hp.pos hr.pos)
      (Nat.coprime_mul_iff_left.mpr ⟨hd,hd'⟩) (((hm.mul hm').mul_left o).trans he))
    have u := single _ (Nat.coprime_mul_iff_left.mpr ⟨hx,hy⟩) he
    rw [Nat.cast_mul] at u
    rwa [num_two s hp hr hc hc' hlr.ne, hl, hr', u, zero_add] at t
  · intro z hz he
    obtain ⟨l,hp,_,hc,hd,hm,hl⟩ := probe_prime hh ha hQ hz 0
    have t := (cast_zero_iff _ _).mpr (H (l*l) (mul_pos hp.pos hp.pos)
      (Nat.coprime_mul_iff_left.mpr ⟨hd,hd⟩) (((hm.mul hm).mul_left o).trans he))
    have u := single _ (Nat.coprime_mul_iff_left.mpr ⟨hz,hz⟩) he
    rw [Nat.cast_mul] at u
    rwa [num_square s hp hc, hl, u, zero_add] at t

end Detector
