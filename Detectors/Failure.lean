import Detectors.SmallSteps
import Detectors.Calculator

/-!
# A necessary condition for the general-step obstruction
-/
namespace Detector
variable {A a C U L p q X d : ℕ} {B : ℤ}

theorem Reduced.transfer_dvd (H : Reduced A B U a L C) (hd : d ∣ A) :
    d ∣ B.natAbs ↔ d ∣ U*C := by
  have he := H.shift.of_dvd (Int.natCast_dvd_natCast.mpr hd)
  rw [← Int.natCast_dvd,← Int.natCast_dvd_natCast,
      ← Int.modEq_zero_iff_dvd,← Int.modEq_zero_iff_dvd]
  exact ⟨he.trans,he.symm.trans⟩

theorem Reduced.fixed_order (H : Reduced A B U a L C) (hq : q.Prime) (hd : q ∣ U) :
    0 < padicValNat q B.natAbs ∧ padicValNat q B.natAbs < padicValNat q A := by
  letI : Fact q.Prime := ⟨hq⟩
  let d := padicValNat q U
  have hq' := H.fixed q hq hd
  have hc := Nat.Coprime.of_dvd_right hq' H.cop
  have hp : 0 < d := (order_ge hq H.up (e := 1)).mpr (by rw [pow_one];exact hd)
  have h1 : q^(d+1) ∣ A := by
    rw [H.step,pow_succ]
    exact mul_dvd_mul pow_padicValNat_dvd (dvd_mul_of_dvd_left hq' _)
  have h2 := (pow_dvd_pow q (Nat.le_succ d)).trans h1
  have he : ¬ q^(d+1) ∣ B.natAbs := by
    rw [H.transfer_dvd h1,(hc.symm.pow_left _).dvd_mul_right]
    exact ((order_eq hq H.up).mp rfl).2
  have hb : 0 < B.natAbs := Nat.pos_of_ne_zero (fun h => he (by rw [h];exact dvd_zero _))
  have hv : padicValNat q B.natAbs = d := (order_eq hq hb).mpr
    ⟨(H.transfer_dvd h2).mpr (dvd_mul_of_dvd_left pow_padicValNat_dvd _),he⟩
  exact hv.symm ▸ (show 0 < d ∧ d < padicValNat q A from ⟨hp,(order_ge hq H.pos).mpr h1⟩)

/-- Failure of the 6 and 10 rule requires another fixed prime. -/
theorem failure_requires (hp : p.Prime) (hA : 0 < A)
    (h : Estar p A B X ≠ min (E p 6 A B X) (E p 10 A B X)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧
      0 < padicValNat q B.natAbs ∧ padicValNat q B.natAbs < padicValNat q A := by
  obtain ⟨U,a,L,C,H⟩ := exists_reduced hA B
  obtain ⟨d,r,hr⟩ := exists_part hp H.up
  have hn : r ≠ 1 := by
    intro he
    have hh := hr.eq
    rw [he,mul_one] at hh
    rw [hh] at H
    exact h (two_weights_reduced H hp 0)
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hn
  have he : q ≠ p := by
    rintro rfl
    exact hq.coprime_iff_not_dvd.mp hr.unit.symm hd
  refine ⟨q,hq,he,H.fixed_order hq ?_⟩
  rw [hr.eq]
  exact dvd_mul_of_dvd_right hd _

theorem two_coprime (hp : p.Prime) (hA : 0 < A) (hc : B.natAbs.Coprime A) (X : ℕ) :
    Estar p A B X = min (E p 6 A B X) (E p 10 A B X) := by
  by_contra h
  obtain ⟨q,hq,_,hb,ha⟩ := failure_requires hp hA h
  have hd : q ∣ A := by rw [← pow_one q];exact (order_ge hq hA).mp (by omega)
  have hn := hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_right hd hc).symm
  rw [padicValNat.eq_zero_of_not_dvd hn] at hb
  omega

end Detector
