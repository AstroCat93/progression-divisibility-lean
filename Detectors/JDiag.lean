import Detectors.RowsTwo

/-!
# Diagonal correction at two
-/
namespace Detector
variable {s v f w C z t : ℕ}

theorem F_J (hz : z.Coprime 2) :
    F s (2^v) (z:ZMod (2^w)) = 0 ↔ Depth 2 w ((coeffs s (2^v)).J (↑(z*z:ℕ))) := by
  rw [← F_depth,square_J,Nat.cast_mul]
  have hu := tight_cop Nat.prime_two (hz.pow_left s)
  rw [Nat.cast_pow] at hu
  exact depth_cancel Nat.prime_two w hu

def SquaresAt (s v w f C : ℕ) :=
  ∀ z : ℕ, z.Coprime 2 → z*z ≡ C [MOD 2^f] → F s (2^v) (z:ZMod (2^w)) = 0

theorem no_diag (hf : 3 ≤ f) (hn : ¬ C ≡ 1 [MOD 8]) : SquaresAt s v w f C := by
  intro z hz he
  have h : z*z ≡ 1 [MOD 2^3] := by
    obtain ⟨a,ha⟩ := odd_sq_eight (Nat.coprime_two_right.mp hz)
    rw [← sq,ha];simp [Nat.ModEq,Nat.add_mod]
  exact (hn ((he.of_dvd (pow_dvd_pow _ hf)).symm.trans h)).elim

theorem J_at (hv : 0 < v) (hs : 0 < s) (hf : 3 ≤ f) (hc : C ≡ 1 [MOD 8])
    (H : SquaresAt s v w f C) (ht : t ≡ C [MOD 2^f]) :
    Depth 2 w ((coeffs s (2^v)).J t) := by
  have ht' : (t:ZMod 8) = 1 := by
    have h := (ht.of_dvd (pow_dvd_pow _ hf)).trans hc
    exact (show (t:ZMod 8) = ↑(1:ℕ) from (ZMod.natCast_eq_natCast_iff _ _ _).mpr h).trans
      Nat.cast_one
  obtain ⟨z,hz,he⟩ := square_of_one_mod8 ht' (max f w)
  have h := (F_J hz).mp (H z hz ((he.of_dvd (pow_dvd_pow _ (le_max_left _ _))).trans ht))
  have hh := cast_cong (he.of_dvd (pow_dvd_pow _ (le_max_right _ _)))
  exact (depth_same (forget_slope hh (J_flat (coeffs_parity hs hv) hh)) le_rfl).mp h

theorem squares_clipped (hv : 0 < v) (hs : 0 < s) (hf : 3 ≤ f) (hc : C ≡ 1 [MOD 8]) :
    SquaresAt s v w f C ↔ w ≤ clip 2 f ((coeffs s (2^v)).J C) := by
  rw [clip_iff]
  constructor
  · intro H
    have h := J_at hv hs hf hc H (Nat.ModEq.refl _)
    refine ⟨?_,h⟩
    by_contra! hw
    have h' := J_at hv hs hf hc H (one_step C f)
    exact slope_obstruction (not_step C f)
      (J_flat (coeffs_parity hs hv) (cast_cong (one_step C f)).symm)
      (depth_down h hw) (depth_down h' hw)
  · rintro ⟨hw,h⟩ z hz he
    rw [F_J hz]
    have hh := cast_cong he
    exact (depth_same (forget_slope hh (J_flat (coeffs_parity hs hv) hh)) hw).mpr h

end Detector
