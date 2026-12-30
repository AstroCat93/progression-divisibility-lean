import Detectors.Grid

/-!
# Elementary dyadic square lifting
-/
namespace Detector

variable {a b n t u f w : ℕ}

theorem toggle (h : a ≡ b [MOD n]) (hu : Odd u) :
    a ≡ b [MOD n*2] ∨ a + n*u ≡ b [MOD n*2] := by
  rw [Nat.modEq_iff_dvd] at h
  obtain ⟨k,hk⟩ := h
  obtain ⟨v,hv⟩ := hu
  rcases Int.even_or_odd k with ⟨r,hr⟩ | ⟨r,hr⟩
  · left; rw [Nat.modEq_iff_dvd]; refine ⟨r,?_⟩
    rw [hk,hr]; push_cast; ring
  · right; rw [Nat.modEq_iff_dvd]; refine ⟨r-v,?_⟩
    rw [hv]; push_cast; rw [hr] at hk
    linear_combination hk

theorem lift_square_step {z : ℕ} (hf : 3 ≤ f) (hz : z.Coprime 2)
    (he : z*z ≡ t [MOD 2^f]) : ∃ x, x.Coprime 2 ∧ x*x ≡ t [MOD 2^(f+1)] := by
  let u := z+2^(f-2)
  have hu : Odd u := (Nat.coprime_two_right.mp hz).add_even (even_two.pow_of_ne_zero (by omega))
  rw [pow_succ]
  rcases toggle he hu with h | h
  · exact ⟨z,hz,h⟩
  · refine ⟨z+2^(f-1),Nat.coprime_two_right.mpr
      ((Nat.coprime_two_right.mp hz).add_even (even_two.pow_of_ne_zero (by omega))),?_⟩
    have heq : (z+2^(f-1))*(z+2^(f-1)) = z*z+2^f*u := by
      unfold u
      rw [show f-1 = f-2+1 by omega,pow_succ,
        show (2:ℕ)^f = 2^(f-2)*2^2 by rw [← pow_add]; congr 1; omega]
      ring
    rwa [heq]

theorem square_of_one_mod8 (ht : (t:ZMod 8) = 1) (f : ℕ) :
    ∃ z, z.Coprime 2 ∧ z*z ≡ t [MOD 2^f] := by
  have hb : 1*1 ≡ t [MOD 8] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using ht.symm)
  rcases le_total f 3 with h | h
  · exact ⟨1,Nat.coprime_one_left _,hb.of_dvd (pow_dvd_pow 2 h)⟩
  · induction f, h using Nat.le_induction with
    | base => exact ⟨1,Nat.coprime_one_left _,hb⟩
    | succ i hi ih =>
      obtain ⟨z,hz,he⟩ := ih
      exact lift_square_step hi hz he

theorem two_powers_gap {p : ℕ} (hp : p.Prime)
    (h0 : a ≡ b [MOD p^w]) (h1 : a+p^f ≡ b [MOD p^w]) : w ≤ f := by
  have h : a+p^f ≡ a+0 [MOD p^w] := by simpa using h1.trans h0.symm
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' a h))

end Detector
