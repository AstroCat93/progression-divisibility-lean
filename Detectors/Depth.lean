import Detectors.Calculator
import Detectors.ThreeOrders

/-!
# Exact and truncated orders of signed integers

All comparisons at zero use divisibility. No finite order is assigned to
zero in a minimisation.
-/
namespace Detector
variable {p w e d m i j : ℕ} {x y z : ℤ}

abbrev Depth (p e : ℕ) (x : ℤ) := (p:ℤ)^e ∣ x

structure Tight (p e : ℕ) (x : ℤ) : Prop where
  lo : Depth p e x
  hi : ¬Depth p (e+1) x

theorem depth_abs : Depth p e x ↔ p^e ∣ x.natAbs := by
  rw [Depth,← Nat.cast_pow,Int.natCast_dvd]

theorem depth_nat : Depth p e (m:ℤ) ↔ p^e ∣ m := by
  rw [Depth,← Nat.cast_pow,Int.natCast_dvd_natCast]

theorem depth_cast : Depth p e x ↔ (x:ZMod (p^e)) = 0 := by
  rw [Depth,← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem depth_cong : Depth p e (x-y) ↔ x ≡ y [ZMOD (p:ℤ)^e] := by
  rw [Depth,← Int.modEq_iff_dvd]
  exact ⟨Int.ModEq.symm,Int.ModEq.symm⟩

theorem depth_down (h : Depth p e x) (he : d ≤ e) : Depth p d x :=
  (pow_dvd_pow _ he).trans h

theorem depth_add (h : Depth p e x) (h' : Depth p d y) :
    Depth p (e+d) (x*y) := by
  rw [Depth,pow_add];exact mul_dvd_mul h h'

theorem depth_same (he : x ≡ y [ZMOD (p:ℤ)^w]) (h : e ≤ w) :
    Depth p e x ↔ Depth p e y := by
  have hh := he.of_dvd (pow_dvd_pow _ h)
  rw [Depth,Depth,← Int.modEq_zero_iff_dvd,← Int.modEq_zero_iff_dvd]
  exact ⟨hh.symm.trans,hh.trans⟩

theorem Tight.congr (h : Tight p e x) (he : x ≡ y [ZMOD (p:ℤ)^w]) (hw : e < w) :
    Tight p e y :=
  ⟨(depth_same he hw.le).mp h.lo,mt (depth_same he hw).mpr h.hi⟩

theorem Tight.ne (h : Tight p e x) : x ≠ 0 :=
  fun hz => h.hi (by rw [hz];exact dvd_zero _)

theorem tight_iff (hp : p.Prime) (hx : x ≠ 0) :
    Tight p e x ↔ padicValNat p x.natAbs = e := by
  rw [order_eq hp (Int.natAbs_pos.mpr hx),← depth_abs,← depth_abs]
  exact ⟨fun h => ⟨h.lo,h.hi⟩,fun h => ⟨h.1,h.2⟩⟩

theorem tight_nat (hp : p.Prime) (hm : 0 < m) :
    Tight p e m ↔ padicValNat p m = e := by
  rw [tight_iff hp (by omega),Int.natAbs_natCast]

theorem tight_zero : Tight p 0 x ↔ ¬(p:ℤ) ∣ x := by
  refine ⟨fun h => ?_,fun h => ⟨by rw [Depth,pow_zero]; exact one_dvd _,?_⟩⟩
  · simpa only [Depth,zero_add,pow_one] using h.hi
  · simpa only [Depth,zero_add,pow_one] using h

theorem Tight.mul (hp : p.Prime) (hx : Tight p e x) (hy : Tight p d y) :
    Tight p (e+d) (x*y) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [tight_iff hp (mul_ne_zero hx.ne hy.ne),Int.natAbs_mul,
    padicValNat.mul (Int.natAbs_ne_zero.mpr hx.ne) (Int.natAbs_ne_zero.mpr hy.ne),
    (tight_iff hp hx.ne).mp hx,(tight_iff hp hy.ne).mp hy]

theorem Tight.iff (h : Tight p e x) : Depth p w x ↔ w ≤ e := by
  exact ⟨fun hw => by
    by_contra! hn
    exact h.hi (depth_down hw hn),fun hw => depth_down h.lo hw⟩

theorem Tight.neg (h : Tight p e x) : Tight p e (-x) :=
  ⟨dvd_neg.mpr h.lo,mt dvd_neg.mp h.hi⟩

theorem Tight.sub (h : Tight p e x) (hy : Depth p (e+1) y) : Tight p e (x-y) := by
  apply h.congr (w := e+1) _ (by omega)
  rw [Int.modEq_iff_dvd,show x-y-x = -y by ring]
  exact dvd_neg.mpr hy

theorem Tight.add (h : Tight p e x) (hy : Depth p (e+1) y) : Tight p e (x+y) := by
  simpa only [sub_neg_eq_add] using h.sub (dvd_neg.mpr hy)

/-- Truncated divisibility depth. Only values through precision r are used. -/
def clip (p : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | r+1, x => if (p:ℤ)^(r+1) ∣ x then r+1 else clip p r x

theorem clip_bound (p m : ℕ) (x : ℤ) : clip p m x ≤ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [clip];split <;> omega

theorem clip_iff : e ≤ clip p m x ↔ e ≤ m ∧ Depth p e x := by
  induction m with
  | zero =>
    rw [clip]
    exact ⟨fun h => ⟨h,by rw [Nat.eq_zero_of_le_zero h,Depth,pow_zero];exact one_dvd _⟩,And.left⟩
  | succ m ih =>
    rw [clip]
    split
    · rename_i h
      exact ⟨fun he => ⟨he,depth_down h he⟩,And.left⟩
    · rename_i h
      rw [ih]
      refine ⟨fun hv => ⟨by omega,hv.2⟩,fun hv => ⟨?_,hv.2⟩⟩
      by_contra! hn
      exact h (depth_down hv.2 hn)

theorem clip_lo (p m : ℕ) (x : ℤ) : Depth p (clip p m x) x := (clip_iff.mp le_rfl).2

theorem clip_exact (h : clip p m x < m) : Tight p (clip p m x) x := by
  refine ⟨clip_lo _ _ _,fun hd => ?_⟩
  have := clip_iff.mpr ⟨h,hd⟩
  omega

theorem clip_cong (h : x ≡ y [ZMOD (p:ℤ)^m]) : clip p m x = clip p m y := by
  apply le_antisymm
  · have hb := clip_bound p m x
    exact clip_iff.mpr ⟨hb,(depth_same h hb).mp (clip_lo _ _ _)⟩
  · have hb := clip_bound p m y
    exact clip_iff.mpr ⟨hb,(depth_same h hb).mpr (clip_lo _ _ _)⟩

theorem clip_val (hp : p.Prime) (hx : x ≠ 0) :
    clip p m x = min m (padicValNat p x.natAbs) := by
  apply le_antisymm
  · rw [le_min_iff,order_ge hp (Int.natAbs_pos.mpr hx),← depth_abs]
    exact ⟨clip_bound _ _ _,clip_lo _ _ _⟩
  · rw [clip_iff,depth_abs,← order_ge hp (Int.natAbs_pos.mpr hx)]
    exact ⟨min_le_left _ _,min_le_right _ _⟩

variable {s h t u f C v X : ℕ} {B : ℤ}

theorem K_depth : Depth p w (K s h (u:ℤ) t) ↔ K s h (u:ZMod (p^w)) t = 0 := by
  rw [depth_cast]
  simp only [K,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

theorem F_depth : Depth p w (F s h (u:ℤ)) ↔ F s h (u:ZMod (p^w)) = 0 := by
  rw [depth_cast]
  simp only [F,W,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

theorem pure_order_of_tests (hp : p.Prime) (hf : 0 < f) (hc : C.Coprime p)
    (hb : ((p^v*C:ℕ):ℤ) ≡ B [ZMOD ((p^(v+f):ℕ):ℤ)]) (hs : Odd s)
    (H : ∀ w, Tests s (p^v) (p^f) 1 C (p^w) ↔ w ≤ m) (X : ℕ) :
    padicValNat p (g s (p^(v+f)) B X) = m - cost p s := by
  have hh (e : ℕ) : p^e ∣ g s (p^(v+f)) B X ↔ cost p s + e ≤ m :=
    (pure_local hp hf hc hb hs).trans (H _)
  have hl := (hh 0).mp (by rw [pow_zero];exact one_dvd _)
  rw [order_g hp (pow_pos hp.pos _) hs,hh,hh]
  omega

theorem pure_order_of_rows (hp : p.Prime) (h2 : p ≠ 2) (hf : 0 < f) (hc : C.Coprime p)
    (hb : ((p^v*C:ℕ):ℤ) ≡ B [ZMOD ((p^(v+f):ℕ):ℤ)]) (hs : Odd s)
    (H : ∀ w, (∀ t, t ≡ C [MOD p^f] → Row s (p^v) p w t) ↔ w ≤ m) (X : ℕ) :
    padicValNat p (g s (p^(v+f)) B X) = m - cost p s :=
  pure_order_of_tests hp hf hc hb hs (fun w => (pure_rows hp h2 hf hc).trans (H w)) X

end Detector
