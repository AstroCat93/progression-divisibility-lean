import Detectors.OmegaTwo

/-!
# Dyadic pair minimum with no search through product lifts
-/
namespace Detector
variable {s i v w f C x t : ℕ}

theorem row_factors : Row (2*i+1) (2^v) 2 w t ↔
    ∀ x : ℕ, x.Coprime 2 → Depth 2 w (((x:ℤ)^2+t) *
      (coeffs (2*i+1) (2^v)).q i ((x:ℤ)^2) t) := by
  simp only [Row,← K_depth,fixed_quotient]

theorem rows_ceiling (hv : 0 < v) (hf : 3 ≤ f) (hc : C.Coprime 2) (ho : Odd s)
    (H : ∀ t, t ≡ C [MOD 2^f] → Row s (2^v) 2 w t) : w ≤ f+omegaTwo C := by
  by_contra! h
  obtain ⟨i,rfl⟩ := ho
  obtain ⟨x,y,hx,hy,he,ha,hb⟩ := omega_at_two hf C
  have hl : omegaTwo C + (f+1) ≤ w := by omega
  have h0 := ha.remove Nat.prime_two (depth_down
    (row_factors.mp (H C (Nat.ModEq.refl _)) x hx) hl)
  have h1 := hb.remove Nat.prime_two (depth_down
    (row_factors.mp (H _ (one_step C f)) y hy) hl)
  have hf' : 0 < f := by omega
  have ht := class_unit hf' hc (one_step C f)
  have hs := coeffs_parity (show 0 < 2*i+1 by omega) hv
  exact slope_obstruction (not_step C f)
    (q_flat hs i he (cast_cong (one_step C f)).symm (pos_square hx)
      (cast_odd hc) (pos_square hy) (cast_odd ht)) h0 h1

theorem q_floor (hv : 0 < v) (hf : 3 ≤ f) (hc : C.Coprime 2) (hw : w ≤ f+omegaTwo C)
    (H : Row (2*i+1) (2^v) 2 w C) (hx : x.Coprime 2) :
    Depth 2 (w-f) ((coeffs (2*i+1) (2^v)).q i ((x:ℤ)^2) C) := by
  by_cases h : w ≤ f
  · rw [Nat.sub_eq_zero_of_le h,Depth,pow_zero];exact one_dvd _
  have hb := omega_le C
  obtain ⟨y,hy,ha⟩ := omega_at C
  have hy' := ha.remove Nat.prime_two (depth_down (row_factors.mp H y hy)
    (show omegaTwo C+(w-f) ≤ w by omega))
  have he := (square_eight hx).trans (square_eight hy).symm
  have ht := cast_odd hc
  have hd := q_flat (coeffs_parity (show 0 < 2*i+1 by omega) hv) i he (Int.ModEq.refl _)
    (pos_square hx) ht (pos_square hy) ht
  exact (depth_same (forget_slope (Int.ModEq.refl _) hd) (by omega)).mpr hy'

theorem row_extend (hv : 0 < v) (hf : 3 ≤ f) (hc : C.Coprime 2) (ho : Odd s)
    (hw : w ≤ f+omegaTwo C) (H : Row s (2^v) 2 w C) (ht : t ≡ C [MOD 2^f]) :
    Row s (2^v) 2 w t := by
  obtain ⟨i,rfl⟩ := ho
  have htu := class_unit (by omega) hc ht
  let L := coeffs (2*i+1) (2^v)
  rw [row_factors]
  intro x hx
  have hq := q_flat (coeffs_parity (show 0 < 2*i+1 by omega) hv) i (Int.ModEq.refl _)
    (cast_cong ht) (pos_square hx) (cast_odd htu) (pos_square hx) (cast_odd hc)
  have h0 := row_factors.mp H x hx
  have h1 := depth_down (depth_add (depth_cong.mpr (cast_cong ht)) (q_floor hv hf hc hw H hx))
    (show w ≤ f+(w-f) by omega)
  have h2 := depth_down (depth_add (omega_lower ht hf hx)
    (depth_cong.mpr (forget_slope (cast_cong ht) hq))) (show w ≤ omegaTwo C+f by omega)
  have he (X T U a b : ℤ) : (X+T)*a = (X+U)*b+(T-U)*b+(X+T)*(a-b) := by ring
  rw [he _ _ (C:ℤ) _ (L.q i ((x:ℤ)^2) C)]
  exact dvd_add (dvd_add h0 h1) h2

theorem rows_clipped (hv : 0 < v) (hf : 3 ≤ f) (hc : C.Coprime 2) (ho : Odd s) :
    (∀ t, t ≡ C [MOD 2^f] → Row s (2^v) 2 w t) ↔ w ≤ f+omegaTwo C ∧ Row s (2^v) 2 w C :=
  ⟨fun H => ⟨rows_ceiling hv hf hc ho H,H C (Nat.ModEq.refl _)⟩,
    fun H _ => row_extend hv hf hc ho H.1 H.2⟩

end Detector
