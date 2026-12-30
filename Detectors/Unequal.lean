import Detectors.Bracket

/-!
# The order at product 1 when the leading orders differ
-/
namespace Detector
variable {p z i m r s g w d e : ℕ} {x y : ℤ}

theorem unequal_sum (hx : Tight p d x) (hy : Tight p e y) (hn : d ≠ e) :
    Tight p (min d e) (x+y) := by
  rcases lt_or_gt_of_ne hn with h|h
  · rw [min_eq_left h.le]
    exact hx.add (depth_down hy.lo h)
  rw [min_eq_right h.le,add_comm]
  exact hy.add (depth_down hx.lo h)

def leading (p m r : ℕ) := eta p 2 + min (eta p (2*m)) (r + eta p 4)

theorem bracket_lower (hp : p.Prime) (h2 : p ≠ 2) (hm : 0 < m) (r : ℕ)
    (hi : i.Coprime p) :
    Depth p (leading p m r) (bracket m ((p:ℤ)^r) ((i:ℤ)^2)) := by
  have h1 := gap_depth hp h2 hi (show 0 < 2 by decide)
  have h2' := gap_depth hp h2 hi (show 0 < 2*m by omega)
  have h4 := gap_depth hp h2 hi (show 0 < 4 by decide)
  rw [pow_mul] at h2'
  rw [show 4 = 2*2 by rfl,pow_mul] at h4
  unfold leading bracket inside
  apply depth_add
  · rw [← neg_sub];exact dvd_neg.mpr h1
  · apply dvd_add
    · exact dvd_mul_of_dvd_right (depth_down h2' (min_le_left _ _)) _
    · exact depth_down (depth_add (tight_power hp r).lo h4) (min_le_right _ _)

theorem Generator.bracket_unequal (hz : Generator p z) (hp : p.Prime) (hm : 0 < m)
    (hr : 0 < r) (hn : eta p (2*m) ≠ r + eta p 4) :
    Tight p (leading p m r) (bracket m ((p:ℤ)^r) ((z:ℤ)^2)) := by
  have h1 := hz.gap hp (show 0 < 2 by decide)
  have h2' := hz.gap hp (show 0 < 2*m by omega)
  have h4 := hz.gap hp (show 0 < 4 by decide)
  rw [pow_mul] at h2'
  rw [show 4 = 2*2 by rfl,pow_mul] at h4
  have hu := tight_cop hp (hz.cop.pow_left 2)
  rw [Nat.cast_pow] at hu
  have hP := tight_power hp r
  have ha := Tight.mul hp (hu.sub (depth_down hP.lo hr)) h2'
  rw [zero_add] at ha
  have hc := unequal_sum ha (Tight.mul hp hP h4) hn
  unfold leading bracket inside
  rw [← neg_sub  _ (1:ℤ)]
  exact Tight.mul hp h1.neg hc

theorem row_unequal (hp : p.Prime) (h2 : p ≠ 2) (hg : 0 < g) (hs : 3 ≤ s) (hw : w ≤ s)
    (hn : eta p (2*(s+1)) ≠ 2*g + eta p 4) :
    Row s (p^g) p w 1 ↔ w ≤ leading p (s+1) (2*g) := by
  rw [row_bracket hp hg hs hw]
  obtain ⟨z,hz⟩ := generator_exists hp
  exact ⟨fun H => (hz.bracket_unequal hp (by omega) (by omega) hn).iff.mp (H z hz.cop),
    fun hl _ hi => depth_down (bracket_lower hp h2 (by omega) _ hi) hl⟩

end Detector
