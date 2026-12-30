import Detectors.Flat

/-!
# Choosing the first factor at two
-/
namespace Detector
variable {p w k d f C t x y : ℕ} {X Y : ℤ}

theorem Tight.remove (h : Tight p d X) (hp : p.Prime) (hxy : Depth p (d+k) (X*Y)) :
    Depth p k Y := by
  by_contra hn
  have he : clip p k Y < k := by
    by_contra! h'
    exact hn (depth_down (clip_lo p k Y) h')
  have hl := Tight.mul hp h (clip_exact he)
  have := hl.iff.mp hxy
  omega

theorem cast_cong (ht : t ≡ C [MOD p^f]) : (t:ℤ) ≡ C [ZMOD (p:ℤ)^f] := by
  rw [← Nat.cast_pow,Int.natCast_modEq_iff]
  exact ht

theorem cast_odd (hx : x.Coprime 2) : (x:ℤ) ≡ 1 [ZMOD 2] := by
  obtain ⟨u,hu⟩ := Nat.coprime_two_right.mp hx
  unfold Int.ModEq
  omega

theorem square_eight (hx : x.Coprime 2) : (x:ℤ)^2 ≡ 1 [ZMOD (2:ℤ)^3] := by
  obtain ⟨u,hu⟩ := odd_sq_eight (Nat.coprime_two_right.mp hx)
  rw [← Nat.cast_pow,hu]
  unfold Int.ModEq
  omega

theorem pos_square (hx : x.Coprime 2) : (x:ℤ)^2 ≡ 1 [ZMOD 2] :=
  (square_eight hx).of_dvd (by decide)

theorem one_step (C f : ℕ) : C+2^f ≡ C [MOD 2^f] := by simp [Nat.ModEq,Nat.add_mod]

theorem not_step (C f : ℕ) :
    ¬ (C:ℤ) ≡ (↑(C+2^f:ℕ):ℤ) [ZMOD (2:ℤ)^(f+1)] := by
  rw [show (2:ℤ) = ↑(2:ℕ) by rfl,← Nat.cast_pow,Int.natCast_modEq_iff]
  intro h
  have := two_powers_gap Nat.prime_two (Nat.ModEq.refl C) h.symm
  omega

def omegaTwo (C : ℕ) := clip 2 3 ((C:ℤ)+1)

theorem omega_le (C : ℕ) : omegaTwo C ≤ 3 := clip_bound _ _ _

theorem omega_eq (ht : t ≡ C [MOD 2^f]) (hf : 3 ≤ f) : omegaTwo t = omegaTwo C :=
  clip_cong ((cast_cong (ht.of_dvd (pow_dvd_pow 2 hf))).add_right 1)

theorem omega_lower (ht : t ≡ C [MOD 2^f]) (hf : 3 ≤ f) (hx : x.Coprime 2) :
    Depth 2 (omegaTwo C) ((x:ℤ)^2 + t) := by
  rw [← omega_eq ht hf,add_comm]
  exact (depth_same ((square_eight hx).add_left _) (omega_le _)).mpr (clip_lo _ _ _)

theorem omega_at (C : ℕ) :
    ∃ x : ℕ, x.Coprime 2 ∧ Tight 2 (omegaTwo C) ((x:ℤ)^2+C) := by
  by_cases h : Depth 2 (omegaTwo C+1) ((C:ℤ)+1)
  · have he : omegaTwo C = 3 :=
      le_antisymm (omega_le C) (not_lt.mp fun ht => (clip_exact ht).hi h)
    rw [he] at h ⊢
    refine ⟨3,by decide,?_⟩
    norm_num [Depth] at h
    constructor <;> norm_num [Depth] <;> omega
  · refine ⟨1,by decide,?_⟩
    rw [Nat.cast_one,one_pow,add_comm]
    exact ⟨clip_lo _ _ _,h⟩

theorem omega_at_two (hf : 3 ≤ f) (C : ℕ) :
    ∃ x y : ℕ, x.Coprime 2 ∧ y.Coprime 2 ∧ (x:ℤ)^2 ≡ (y:ℤ)^2 [ZMOD (2:ℤ)^f] ∧
      Tight 2 (omegaTwo C) ((x:ℤ)^2+C) ∧
      Tight 2 (omegaTwo C) ((y:ℤ)^2+(↑(C+2^f:ℕ):ℤ)) := by
  obtain ⟨x,hx,h0⟩ := omega_at C
  rcases eq_or_lt_of_le hf with h|h
  · subst f
    obtain ⟨y,hy,h1⟩ := omega_at (C+2^3)
    rw [omega_eq (one_step C 3) le_rfl] at h1
    exact ⟨x,y,hx,hy,(square_eight hx).trans (square_eight hy).symm,h0,h1⟩
  exact ⟨x,x,hx,hx,Int.ModEq.refl _,h0,h0.congr
    ((cast_cong (one_step C f)).symm.add_left _) (lt_of_le_of_lt (omega_le C) h)⟩

end Detector
