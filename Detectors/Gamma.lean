import Detectors.Extract
import Detectors.Orders

/-!
# The common factor outside 6a
-/
namespace Detector
open Finset
variable {s U L A X a C Q h p d R e : ℕ} {B : ℤ}

def gamma (s U L : ℕ) :=
  if s = 1 then (sigma 1 U).gcd (sigma 3 U)
  else (sigma s U).gcd ((sigma (s+2) U).gcd (L^2*sigma (s-2) U))

def tau (U : ℕ) := U.divisors.card

def gammaStar (U : ℕ) : ℕ :=
  (range (tau U)).gcd fun i => sigma (2*i+1) U

theorem dvd_gamma :
    Q ∣ gamma s U L ↔ Q ∣ sigma s U ∧ Q ∣ sigma (s+2) U ∧
      (s ≠ 1 → Q ∣ L^2*sigma (s-2) U) := by
  by_cases h1 : s = 1
  · subst s
    simp [gamma,Nat.dvd_gcd_iff]
  · simp [gamma,h1,Nat.dvd_gcd_iff]

theorem coordinates_iff (hs : Odd s) :
    Coordinates s h Q ↔ Q ∣ gamma s h h := by
  rw [Coordinates, dvd_gamma, moment_zero, moment_zero, moment_shift]
  by_cases h1 : s = 1
  · subst s
    rw [moment_s2_first]
    exact ⟨fun h => ⟨h.1,h.2.2.1,fun hn => (hn rfl).elim⟩, fun h =>
      ⟨h.1,dvd_mul_of_dvd_right h.1 _,h.2.1,dvd_mul_of_dvd_right h.1 _⟩⟩
  · have h3 : 3 ≤ s := by obtain ⟨i,hi⟩ := hs; omega
    rw [moment_s2 (by omega)]
    exact ⟨fun h => ⟨h.1,h.2.2.1,fun _ => h.2.1⟩,fun h =>
      ⟨h.1,h.2.2 h1,h.2.1,dvd_mul_of_dvd_right h.1 _⟩⟩

theorem sigma_pp_unit (hp : p.Prime) (j : ℕ) {u : ℕ} (hu : 0 < u) :
    p.Coprime (sigma u (p^j)) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  letI : Fact p.Prime := ⟨hp⟩
  exact one_ne_zero ((sigma_mod_prime hp j hu).symm.trans ((cast_zero_iff _ _).mpr hd))

theorem gamma_prime_part (hp : p.Prime) (hc : U.Coprime p) (hs : Odd s) (j : ℕ) :
    Coordinates s (U*p^j) (p^e) ↔ p^e ∣ gamma s U (p^j) := by
  have hU := hc.pow_right j
  rw [coordinates_iff hs,dvd_gamma,dvd_gamma, sigma_mul _ hU,sigma_mul _ hU,sigma_mul _ hU,
    ((sigma_pp_unit hp j hs.pos).pow_left e).dvd_mul_right,
    ((sigma_pp_unit hp j (show 0 < s+2 by omega)).pow_left e).dvd_mul_right]
  refine and_congr_right fun _ => and_congr_right fun _ => imp_congr_right fun h1 => ?_
  have hu : 0 < s-2 := by obtain ⟨i,hi⟩ := hs; omega
  rw [mul_pow, mul_assoc, ((hc.symm.pow_right 2).pow_left e).dvd_mul_left,
    ← mul_assoc, ((sigma_pp_unit hp j hu).pow_left e).dvd_mul_right]

theorem gamma_strip (H : Part p L d R) :
    p^e ∣ gamma s U L ↔ p^e ∣ gamma s U (p^d) := by
  rw [dvd_gamma,dvd_gamma,H.eq,mul_pow,mul_right_comm,
    ((H.unit.symm.pow_right 2).pow_left e).dvd_mul_right]

theorem gamma_mono {D : ℕ} (h : D ∣ L) : gamma s U D ∣ gamma s U L := by
  obtain ⟨ha,hb,hc⟩ := dvd_gamma.mp (dvd_refl (gamma s U D))
  exact dvd_gamma.mpr ⟨ha,hb,fun hs => (hc hs).trans
    (mul_dvd_mul (pow_dvd_pow_of_dvd h 2) (dvd_refl _))⟩

theorem g_external (H : Reduced A B U a L C) (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : ¬p ∣ a) (hs : Odd s) : p^e ∣ g s A B X ↔ p^e ∣ gamma s U L := by
  obtain ⟨d,r,hl⟩ := exists_part hp H.lp
  have hc := hp.coprime_iff_not_dvd.mpr ha
  have hu := H.fixed.coprime hc
  rw [g_local H hp hl hs,cost_large hp h5,zero_add,gamma_strip hl]
  constructor
  · intro h
    have hd := h d ⟨le_rfl,fun h => (ha h).elim⟩
    exact (gamma_prime_part hp hu hs d).mp
      (hd.extract hp h5 H.ap ha (hc.pow_left _) H.cop hs)
  · intro hd j hj
    exact ((gamma_prime_part hp hu hs j).mpr
      (hd.trans (gamma_mono (pow_dvd_pow _ hj.1)))).tests

theorem joint_external_all (H : Reduced A B U a L C) (hp : p.Prime)
    (h5 : 5 ≤ p) (ha : ¬p ∣ a) :
    p^e ∣ joint A B X ↔ ∀ u, Odd u → p^e ∣ sigma u U := by
  rw [dvd_joint_iff H.pos]
  constructor
  · intro h u hu
    exact (dvd_gamma.mp ((g_external H hp h5 ha hu).mp (h u hu))).1
  · intro h u hu
    apply (g_external H hp h5 ha hu).mpr
    refine dvd_gamma.mpr ⟨h _ hu,h _ (hu.add_even even_two),fun hn =>
      dvd_mul_of_dvd_right (h _ ?_) _⟩
    obtain ⟨k,hk⟩ := hu
    exact ⟨k-1,by omega⟩

end Detector
