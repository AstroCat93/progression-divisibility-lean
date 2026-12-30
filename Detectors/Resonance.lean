import Detectors.Regular

/-!
# Odd unit classes with the full half-period

Multiplying a regular argument by 1+p supplies the sharp upper bound,
including a possible high order of the exponent.
-/
namespace Detector
variable {p x z t i j s w f C X : ℕ} {B : ℤ}

theorem odd_half (hp : p.Prime) (h2 : p ≠ 2) :
    2*(p/2) = p-1 ∧ 0 < p/2 ∧ p/2 < p := by
  have := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have := hp.two_le
  omega

theorem split_resonance (hp : p.Prime) (h2 : p ≠ 2) (hs : Odd s) (hd : p-1 ∣ 2*s) :
    ∃ u, Odd u ∧ s = p/2*u ∧ padicValNat p s = padicValNat p u := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨he,hh,hl⟩ := odd_half hp h2
  rw [← he,Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hd
  obtain ⟨u,rfl⟩ := hd
  have hu := (Nat.odd_mul.mp hs).2
  have hn : ¬p ∣ p/2 := fun hd => (not_le_of_gt hl) (Nat.le_of_dvd hh hd)
  exact ⟨u,hu,rfl,by rw [padicValNat.mul hh.ne' hu.pos.ne',
    padicValNat.eq_zero_of_not_dvd hn,zero_add]⟩

theorem half_power (hp : p.Prime) (h2 : p ≠ 2) (hx : x.Coprime p) :
    ((x:ZMod p)^2)^(p/2) = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← pow_mul,(odd_half hp h2).1]
  exact ZMod.pow_card_sub_one_eq_one ((ZMod.isUnit_iff_coprime _ _).mpr hx).ne_zero

theorem Regular.scale (H : Regular p t x) : Regular p t (x*(1+p)) := by
  have ht : (↑(x*(1+p):ℕ):ZMod p) = x := by
    rw [Nat.cast_mul,Nat.cast_add,ZMod.natCast_self,add_zero,Nat.cast_one,mul_one]
  exact ⟨H.unit.mul (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)),
    by rw [ht]; exact H.first,by rw [ht];exact H.second⟩

theorem Regular.dvd (H : Regular p t x) (hp : p.Prime) (hh : Row s 1 p w t) :
    p^w ∣ (x^2)^s+t^s := by
  have hv := Nat.add_pos_left (pow_pos (pow_pos (cop_pos hp H.unit) 2) s) (t^s)
  have ht := (tight_nat hp hv).mpr rfl
  have hk := (H.exact_pair hp ht).iff.mp (K_depth.mpr (hh x H.unit))
  exact (order_ge hp hv).mp hk

theorem row_cap_odd (hp : p.Prime) (hl : 7 ≤ p) (hs : Odd s) (H : Row s 1 p w t) :
    w ≤ 1 + padicValNat p s := by
  letI : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by omega
  obtain ⟨x,hx⟩ := exists_regular hp hl t
  have hm := ((Nat.modEq_zero_iff_dvd.mpr (hx.scale.dvd hp H)).trans
    (Nat.modEq_zero_iff_dvd.mpr (hx.dvd hp H)).symm).add_right_cancel' (t^s)
  rw [mul_pow,mul_pow,← pow_mul (1+p)] at hm
  have hn : (1+p)^(2*s) ≡ 1 [MOD p^w] := by
    apply Nat.ModEq.cancel_left_of_coprime (((hx.unit.pow_left 2).pow_left s).pow_right w).symm
    rwa [mul_one]
  have hu := principal_one_add hp (f:=1) (by decide) (by omega)
  rw [pow_one] at hu
  have hd := (principal_cong_iff hu hp).mp hn
  have h0 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  rw [← order_ge hp (mul_pos (by decide : 0 < 2) hs.pos),padicValNat.mul (by decide)
    hs.pos.ne',padicValNat.eq_zero_of_not_dvd h0] at hd
  omega

theorem row_nonsquare (hp : p.Prime) (hl : 7 ≤ p) (hs : Odd s)
    (hd : p-1 ∣ 2*s) (hn : (t:ZMod p)^(p/2) = -1) :
    BestRow s 1 p t (1 + padicValNat p s) := by
  letI : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by omega
  obtain ⟨u,hu,he,hv⟩ := split_resonance hp h2 hs hd
  intro w
  refine ⟨row_cap_odd hp hl hs,fun hw x hx => ?_⟩
  have hh : p ∣ (x^2)^(p/2)+t^(p/2) := by
    rw [← cast_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
      half_power hp h2 hx,hn,add_neg_cancel]
  have hc := hp.coprime_iff_not_dvd.mp ((hx.pow_left 2).pow_left (p/2)).symm
  have ha := padicValNat.pow_add_pow (hp.odd_of_ne_two h2) hh hc hu
  have hj := Nat.add_pos_left (pow_pos (pow_pos (cop_pos hp hx) 2) (p/2)) (t^(p/2))
  have hh' := (order_ge hp hj (e:=1)).mpr (by rw [pow_one];exact hh)
  have hf : p^w ∣ (x^2)^s+t^s := by
    rw [← order_ge hp (Nat.add_pos_left (pow_pos (pow_pos (cop_pos hp hx) 2) s) (t^s))]
    rw [← pow_mul (x^2) (p/2) u,← pow_mul t (p/2) u,← he] at ha
    omega
  rw [K_unit]
  have h := (cast_zero_iff _ _).mpr hf
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow] at h
  rw [h,mul_zero]

theorem row_square (hp : p.Prime) (hl : 7 ≤ p) (hs : Odd s)
    (hd : p-1 ∣ 2*s) (ht : (t:ZMod p)^(p/2) = 1) : BestRow s 1 p t 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by omega
  obtain ⟨x,hx⟩ := exists_regular hp hl t
  obtain ⟨u,_,he,_⟩ := split_resonance hp h2 hs hd
  have h : ¬p ∣ (x^2)^s+t^s := by
    have hu : IsUnit (2:ZMod p) := by
      simpa only [Nat.cast_ofNat] using
        (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_two_left.mpr (hp.odd_of_ne_two h2))
    rw [← cast_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,he,
      pow_mul,pow_mul,half_power hp h2 hx.unit,ht,one_pow,one_add_one_eq_two]
    exact hu.ne_zero
  have hh : Tight p 0 (↑((x^2)^s+t^s:ℕ)) := by rw [tight_zero,Int.natCast_dvd_natCast];exact h
  exact best_by_point (fun _ _ => by rw [Depth,pow_zero];exact one_dvd _)
    ⟨x,hx.unit,(hx.exact_pair hp hh).hi⟩

theorem unit_large (hp : p.Prime) (hl : 11 ≤ p ∨ (p = 7 ∧ 3 ∣ s)) (hf : 0 < f)
    (hc : C.Coprime p) (hb : (C:ℤ) ≡ B [ZMOD ((p^f:ℕ):ℤ)]) (hs : Odd s) (X : ℕ) :
    padicValNat p (g s (p^f) B X) =
      if p-1 ∣ 2*s ∧ (C:ZMod p)^(p/2) ≠ 1 then 1 + padicValNat p s else 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have h7 : 7 ≤ p := by omega
  have h2 : p ≠ 2 := by omega
  have he (t : ℕ) (ht : t ≡ C [MOD p^f]) : (t:ZMod p) = C :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ht.of_dvd (dvd_pow (dvd_refl _) hf.ne'))
  by_cases hd : p-1 ∣ 2*s
  · by_cases hq : (C:ZMod p)^(p/2) = 1
    · have H (t : ℕ) (ht : t ≡ C [MOD p^f]) : BestRow s 1 p t 0 :=
        row_square hp h7 hs hd (by rw [he t ht,hq])
      rw [uniform_unit_row hp h2 hf hc hb hs H,if_neg (by simp [hq]),Nat.zero_sub]
    · have hn : (C:ZMod p)^(p/2) = -1 := by
        have hh := half_power hp h2 hc
        rw [← pow_mul,mul_comm,pow_mul,sq_eq_one_iff] at hh
        exact hh.resolve_left hq
      have H (t : ℕ) (ht : t ≡ C [MOD p^f]) : BestRow s 1 p t (1+padicValNat p s) :=
        row_nonsquare hp h7 hs hd (by rw [he t ht,hn])
      rw [uniform_unit_row hp h2 hf hc hb hs H,cost_large hp (by omega),if_pos ⟨hd,hq⟩,Nat.sub_zero]
  · have h11 : 11 ≤ p := by
      rcases hl with h|⟨rfl,h⟩
      · exact h
      · exact (hd (mul_dvd_mul (dvd_refl 2) h)).elim
    rw [uniform_unit_row hp h2 hf hc hb hs (fun t _ => nonresonant hp h11 hd t),
      if_neg (by simp [hd]),Nat.zero_sub]

theorem unit_large_square_criterion (hp : p.Prime) (hc : C.Coprime p) :
    (C:ZMod p)^(p/2) ≠ 1 ↔ ¬IsSquare (C:ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [ZMod.euler_criterion p ((ZMod.isUnit_iff_coprime C p).mpr hc).ne_zero]

end Detector
