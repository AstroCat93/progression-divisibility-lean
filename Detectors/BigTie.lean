import Detectors.Unequal

/-!
# Breaking a tie at p ≥ 7

Use x and x² at one generator. The second difference isolates a term of
order exactly r. This avoids differentiation and any search over lifts.
-/
namespace Detector
variable {p s g w r m z : ℕ} {Y : ℤ}

theorem inside_relation (m : ℕ) (P Y : ℤ) :
    inside m P (Y^2) - 2*Y*inside m P Y =
      ((Y^2-P)*(Y^m-1)+2*P*(Y-1))*(Y^m-1) + P*(Y^2-1)*(Y-1)^2 := by
  unfold inside
  rw [← pow_mul,mul_comm 2 m,pow_mul]
  ring

theorem depth_cancel (hp : p.Prime) (w : ℕ) {x y : ℤ} (hx : Tight p 0 x) :
    Depth p w (x*y) ↔ Depth p w y := by
  constructor
  · intro H
    by_contra hn
    have he : clip p w y < w := by
      have := clip_bound p w y
      have := clip_lo p w y
      by_contra! hh
      exact hn (depth_down this hh)
    have ht := Tight.mul hp hx (clip_exact he)
    rw [zero_add] at ht
    exact (not_le.mpr he) (ht.iff.mp H)
  exact fun hd => dvd_mul_of_dvd_right hd _

theorem tie_break (hp : p.Prime) (hr : 0 < r) (hY : Tight p 0 (Y-1))
    (hY' : Tight p 0 (Y^2-1)) (ha : Depth p r (Y^m-1))
    (h : Depth p (r+1) (bracket m ((p:ℤ)^r) Y))
    (h' : Depth p (r+1) (bracket m ((p:ℤ)^r) (Y^2))) : False := by
  have hP := tight_power hp r
  have H := Tight.mul hp (Tight.mul hp hP hY') (Tight.mul hp hY hY)
  rw [add_zero,zero_add,add_zero,← sq] at H
  have h1 : Depth p r (((Y^2-(p:ℤ)^r)*(Y^m-1)+2*(p:ℤ)^r*(Y-1))) :=
    dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hP.lo _) _)
  have H' := depth_down (depth_add h1 ha) (show r+1 ≤ r+r by omega)
  unfold bracket at h h'
  rw [← neg_sub,depth_cancel hp _ hY.neg] at h
  rw [← neg_sub,depth_cancel hp _ hY'.neg] at h'
  have h3 := dvd_sub h' (dvd_mul_of_dvd_right h (2*Y))
  rw [inside_relation] at h3
  exact H.hi ((dvd_add_right H').mp h3)

theorem row_large_tie (hp : p.Prime) (hl : 7 ≤ p) (hg : 0 < g) (hs : 3 ≤ s) (hw : w ≤ s)
    (hn : eta p (2*(s+1)) = 2*g + eta p 4) :
    Row s (p^g) p w 1 ↔ w ≤ leading p (s+1) (2*g) := by
  have h2 : p ≠ 2 := by omega
  have htwo : eta p 2 = 0 := by rw [gap_two_odd hp h2, if_neg (by omega)]
  have hfour : eta p 4 = 0 := by rw [gap_four_odd hp h2, if_neg (by omega)]
  rw [row_bracket hp hg hs hw]
  refine ⟨fun H => ?_, fun hl _ hi => depth_down (bracket_lower hp h2 (by omega) _ hi) hl⟩
  rw [hfour,add_zero] at hn
  rw [leading,htwo,hn,hfour,add_zero,min_self,zero_add]
  by_contra! hh
  obtain ⟨z,hz⟩ := generator_exists hp
  have hY := hz.gap hp (by decide : 0 < 2)
  have hY' := hz.gap hp (by decide : 0 < 4)
  have ha := (hz.gap hp (show 0 < 2*(s+1) by omega)).lo
  rw [hn,pow_mul] at ha
  rw [htwo] at hY
  rw [hfour,show 4 = 2*2 by rfl,pow_mul] at hY'
  have h := H _ (hz.cop.pow_left 2)
  rw [Nat.cast_pow] at h
  exact tie_break hp (by omega) hY hY' ha (depth_down (H z hz.cop) hh) (depth_down h hh)

end Detector
