import Detectors.Depth

/-!
# Orders for the unit-class row

The only factor that depends on the exponent is X^s + T^s. Here X = x^2.
-/
namespace Detector
variable {R : Type*} [CommRing R] {x t p e s r n a b : ℕ}

theorem K_unit (s : ℕ) (x t : R) :
    K s 1 x t = (x^2-1)*(t^2-x^2)*((x^2)^s+t^s) := by
  simp only [K,moment_one,Nat.cast_one]
  ring

theorem cop_pos (hp : p.Prime) (hx : x.Coprime p) : 0 < x := by
  by_contra! h
  exact hp.ne_one ((Nat.coprime_zero_left _).mp (Nat.eq_zero_of_le_zero h ▸ hx))

theorem inject_exp (hp : p.Prime) (h2 : p ≠ 2) (hs : s.Coprime (p-1))
    {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) (he : x^s = y^s) : x = y := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := hp.two_le
  obtain ⟨v,_,hv⟩ := inv_rep (tsub_pos_of_lt hp.one_lt) hs
  have hv' : 0 < s*v := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.ModEq,Nat.zero_mod,
      Nat.mod_eq_of_lt (by omega : 1 < p-1)] at hv
    omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hv').mp hv.symm
  have hh : s*v = (p-1)*k+1 := by omega
  have hu := congrArg (fun z => z^v) he
  change (x^s)^v = (y^s)^v at hu
  rwa [← pow_mul,← pow_mul,hh,pow_succ,pow_succ,pow_mul,pow_mul,
    ZMod.pow_card_sub_one_eq_one hx,ZMod.pow_card_sub_one_eq_one hy,one_pow,one_mul,one_mul] at hu

theorem plus_coprime (hp : p.Prime) (h2 : p ≠ 2) (hs : Odd s) (hc : s.Coprime (p-1))
    (ha : a.Coprime p) (hb : b.Coprime p) (h : ¬p ∣ a+b) :
    ¬p ∣ a^s+b^s := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← cast_zero_iff,Nat.cast_add,← eq_neg_iff_add_eq_zero] at h
  rw [← cast_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,← eq_neg_iff_add_eq_zero,
    ← hs.neg_pow]
  exact mt (inject_exp hp h2 hc ((ZMod.isUnit_iff_coprime _ _).mpr ha).ne_zero
    (neg_ne_zero.mpr ((ZMod.isUnit_iff_coprime _ _).mpr hb).ne_zero)) h

def addCost (p s a b : ℕ) : ℕ :=
  if p ≠ 2 ∧ p ∣ a+b then padicValNat p s else 0

theorem plus_power (hp : p.Prime) (hs : Odd s) (hc : s.Coprime (p-1))
    (ha : a.Coprime p) (hb : b.Coprime p) :
    padicValNat p (a^s+b^s) = padicValNat p (a+b) + addCost p s a b := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases h2 : p = 2
  · subst p
    have he := (tight_nat Nat.prime_two (add_pos (cop_pos hp ha) (cop_pos hp hb))).mpr
      (rfl : padicValNat 2 (a+b) = _)
    obtain ⟨z,hz,h⟩ := odd_quotient (R:=ℤ)
      (Nat.coprime_two_right.mp ha).natCast (Nat.coprime_two_right.mp hb).natCast hs
    have h' : Tight 2 0 z := by
      rw [tight_zero,Nat.cast_ofNat,← even_iff_two_dvd,Int.not_even_iff_odd]
      exact hz
    rw [addCost,if_neg (by simp),← tight_nat hp
      (add_pos (pow_pos (cop_pos hp ha) _) (pow_pos (cop_pos hp hb) _))]
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow,h,← Nat.cast_add]
    exact Tight.mul hp he h'
  by_cases h : p ∣ a+b
  · rw [addCost,if_pos ⟨h2,h⟩]
    exact padicValNat.pow_add_pow (hp.odd_of_ne_two h2) h (hp.coprime_iff_not_dvd.mp ha.symm) hs
  rw [addCost,if_neg (by simp [h]),padicValNat.eq_zero_of_not_dvd
    (plus_coprime hp h2 hs hc ha hb h),padicValNat.eq_zero_of_not_dvd h,add_zero]

def l1 (p r x : ℕ) := clip p r ((x:ℤ)^2-1)
def l2 (p r x t : ℕ) := clip p r ((t:ℤ)^2-(x:ℤ)^2)
def l3 (p r x t : ℕ) := clip p r ((x:ℤ)^2+t)

def score (p r x t : ℕ) := l1 p r x + l2 p r x t + l3 p r x t

def clear (p r x t : ℕ) :=
  l1 p r x < r ∧ l2 p r x t < r ∧ l3 p r x t < r

instance (p r x t : ℕ) : Decidable (clear p r x t) := by unfold clear;infer_instance

theorem unit_score (hp : p.Prime) (hs : Odd s) (hc : s.Coprime (p-1))
    (hx : x.Coprime p) (ht : t.Coprime p) (r : ℕ) :
    Depth p (score p r x t + addCost p s (x^2) t) (K s 1 (x:ℤ) t) ∧
      (clear p r x t → Tight p (score p r x t + addCost p s (x^2) t) (K s 1 (x:ℤ) t)) := by
  have hh := (tight_nat hp
    (add_pos (pow_pos (pow_pos (cop_pos hp hx) 2) s) (pow_pos (cop_pos hp ht) s))).mpr
      (plus_power hp hs hc (hx.pow_left 2) ht)
  have hv : l3 p r x t = min r (padicValNat p (x^2+t)) := by
    have h := add_pos (pow_pos (cop_pos hp hx) 2) (cop_pos hp ht)
    rw [l3,← Nat.cast_pow,← Nat.cast_add,clip_val hp (by omega),Int.natAbs_natCast]
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow] at hh
  rw [K_unit,score,add_assoc (l1 p r x + _)]
  refine ⟨depth_add (depth_add (clip_lo _ _ _) (clip_lo _ _ _))
    (depth_down hh.lo (Nat.add_le_add_right (by rw [hv]; exact min_le_right _ _) _)),?_⟩
  rintro ⟨ha,hb,hc'⟩
  have h3 : l3 p r x t = padicValNat p (x^2+t) := by omega
  rw [h3]
  exact Tight.mul hp (Tight.mul hp (clip_exact ha) (clip_exact hb)) hh

theorem score_mod (p r x t : ℕ) :
    score p r x t = score p r (x % p^r) (t % p^r) ∧
    (clear p r x t ↔ clear p r (x % p^r) (t % p^r)) := by
  have h (y : ℕ) : (y:ℤ) ≡ (↑(y%p^r):ℤ) [ZMOD (p:ℤ)^r] := by
    rw [← Nat.cast_pow,Int.natCast_modEq_iff]
    exact (Nat.mod_mod _ _).symm
  have H1 := clip_cong (((h x).pow 2).sub (Int.ModEq.refl 1))
  have H2 := clip_cong (((h t).pow 2).sub ((h x).pow 2))
  have H3 := clip_cong (((h x).pow 2).add (h t))
  simp only [score,clear,l1,l2,l3,H1,H2,H3,iff_self,true_and]

def BestRow (s h p t e : ℕ) := ∀ w : ℕ, Row s h p w t ↔ w ≤ e

theorem best_by_point
    (lo : ∀ x : ℕ, x.Coprime p → Depth p e (K s n (x:ℤ) t))
    (hi : ∃ x : ℕ, x.Coprime p ∧ ¬Depth p (e+1) (K s n (x:ℤ) t)) :
    BestRow s n p t e := by
  intro w
  constructor
  · intro hw
    obtain ⟨x,hx,h⟩ := hi
    by_contra! hh
    exact h (depth_down (K_depth.mpr (hw x hx)) hh)
  · exact fun hw x hx => K_depth.mp (depth_down (lo x hx) hw)

theorem best_by_score (hp : p.Prime) (hs : Odd s) (hc : s.Coprime (p-1))
    (ht : t.Coprime p)
    (lo : ∀ x : ℕ, x.Coprime p → e ≤ score p r x t + addCost p s (x^2) t)
    (hi : ∃ x : ℕ, x.Coprime p ∧ clear p r x t ∧ score p r x t + addCost p s (x^2) t = e) :
    BestRow s 1 p t e := by
  apply best_by_point
  · exact fun x hx => depth_down (unit_score hp hs hc hx ht r).1 (lo x hx)
  obtain ⟨x,hx,h,he⟩ := hi
  exact ⟨x,hx,he ▸ ((unit_score hp hs hc hx ht r).2 h).hi⟩

end Detector
