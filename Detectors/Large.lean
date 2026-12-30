import Detectors.PrimeForm

/-!
# Nonunit inputs at primes at least five

Only three first-weight probes are needed modulo p. At five, two lifts
of the same unit give an independent obstruction at the next precision.
-/
namespace Detector

variable {p g e s t a o C w : ℕ}

def Row (s h p w t : ℕ) := ∀ x : ℕ, x.Coprime p →
  K s h (x : ZMod (p^w)) t = 0

theorem Row.down {u h : ℕ} (H : Row s h p w t) (hu : u ≤ w) : Row s h p u t :=
  fun x hx => K_map (pow_dvd_pow p hu) (H x hx)

theorem Tests.row {h : ℕ} (H : Tests s h a o C (p^w)) (hp : p.Prime) (ha : 0 < a)
    (ht : t.Coprime a) (ht' : t.Coprime p) (he : o*t ≡ C [MOD a]) : Row s h p w t :=
  fun _ hx => H.K hp ha (ht.mul_right (ht'.pow_right _)) he hx

theorem small_unit (hp : p.Prime) {x : ℕ} (hx : 0 < x) (hlt : x < p) : x.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hx h)).symm

theorem first_large (hp : p.Prime) (h5 : 5 ≤ p) (hg : 0 < g)
    (ht : t.Coprime p) (H : Row 1 (p^g) p 1 t) :
    p = 5 ∧ (t : ZMod p) = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have f (x : ℕ) (hx : 0 < x) (hx' : x < p) :
      (x : ZMod p)^4 + (x : ZMod p)^2*t - ((x : ZMod p)^6 + (t : ZMod p)^3) = 0 := by
    have h := H x (small_unit hp hx hx')
    rwa [pow_one p, K_first_mod hp hg] at h
  have h1 := f 1 (by decide) (by omega)
  have h2 := f 2 (by decide) (by omega)
  have h3 := f 3 (by decide) (by omega)
  simp only [Nat.cast_one,Nat.cast_ofNat] at h1 h2 h3
  have htu := ((ZMod.isUnit_iff_coprime _ _).mpr ht).ne_zero
  have ht2 : (t : ZMod p)^2 = 1 := by
    apply mul_left_cancel₀ htu
    linear_combination -h1
  rcases sq_eq_one_iff.mp ht2 with he | he
  · rw [he] at h2
    have hz : (45 : ZMod p) = 0 := by linear_combination -h2
    have hd : p ∣ 45 := (cast_zero_iff _ _).mp (by simpa only [Nat.cast_ofNat] using hz)
    rw [show 45 = 3^2*5 by decide, hp.dvd_mul] at hd
    rcases hd with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h)
      omega
    · exact ⟨le_antisymm (Nat.le_of_dvd (by decide) h) h5,he⟩
  · rw [he] at h2 h3
    have hz : (51 : ZMod p) = 0 := by linear_combination -h2
    have hz' : (656 : ZMod p) = 0 := by linear_combination -h3
    have hd : p ∣ 51 := (cast_zero_iff _ _).mp (by simpa only [Nat.cast_ofNat] using hz)
    have hd' : p ∣ 656 := (cast_zero_iff _ _).mp (by simpa only [Nat.cast_ofNat] using hz')
    exact (hp.not_dvd_one (show p ∣ Nat.gcd 51 656 from Nat.dvd_gcd hd hd')).elim

private def first25 (n x t : ZMod 25) :=
  6*((1+n^2*t^2)*(x^4+x^2*t) - n*(x^2*t^2+x^4*t)) - (x^6+t^3)

private theorem check25 : ∀ n t : ZMod 25, (n = 0 ∨ n = 5) →
    first25 n 1 t = 0 → first25 n 2 t = 0 → first25 n 7 t = 0 → False := by decide

theorem lift_five (hg : 0 < g) : ¬ Row 1 (5^g) 5 2 t := by
  intro H
  have hp : Nat.Prime 5 := by decide
  have ha : (sigma 1 (5^g) : ZMod 25) = 6 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
    rw [sigma_succ hp,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
    have hc := sigma_geom (R := ZMod 25) hp 1 i
    simp only [Nat.cast_ofNat, pow_one] at hc ⊢
    have hu : IsUnit (1-5 : ZMod 25) := by
      rw [show (1-5 : ZMod 25) = (21 : ℕ) by decide]
      exact (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
    apply hu.mul_right_inj.mp
    have hz : (5 : ZMod 25)*5 = 0 := by decide
    linear_combination 5 * hc + (1-(5 : ZMod 25)^i)*hz
  have h (x : ℕ) (hx : x.Coprime 5) :
      first25 (5^g) x t = 0 := by
    have e := H x hx
    change K 1 (5^g) (x : ZMod 25) t = 0 at e
    rw [K_first,ha,sigma_small hp 3 g (by decide : 25 ∣ 5^3),one_mul,Nat.cast_pow,
      Nat.cast_ofNat] at e
    exact e
  have hn : (5 : ZMod 25)^g = 0 ∨ (5 : ZMod 25)^g = 5 := by
    rcases Nat.eq_or_lt_of_le hg with g1 | g2
    · right; rw [← g1,pow_one]
    · left
      have hd : 25 ∣ 5^g := pow_dvd_pow 5 (show 2 ≤ g by omega)
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using (cast_zero_iff _ _).mpr hd
  exact check25 _ _ hn (h 1 (by decide)) (h 2 (by decide)) (h 7 (by decide))

theorem at_five (hg : 0 < g) (hs : Odd s) (ht : (t : ZMod 5) = 1) :
    Row s (5^g) 5 1 t := by
  intro x hx
  rw [pow_one,ht]
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he : (x : ZMod 5)^4 = 1 :=
    ZMod.pow_card_sub_one_eq_one ((ZMod.isUnit_iff_coprime _ _).mpr hx).ne_zero
  obtain ⟨i,hi⟩ := hs
  have hx2 : (x : ZMod 5)^(2*s+2) = 1 := by
    rw [show 2*s+2 = 4*(i+1) by omega,pow_mul,he,one_pow]
  have hx4 : (x : ZMod 5)^(2*s+4) = x^2 := by
    rw [show 2*s+4 = 2*s+2+2 by omega,pow_add,hx2,one_mul]
  by_cases h : s = 1
  · rw [h,K_first_mod (show Nat.Prime 5 by decide) hg, he, show (x : ZMod 5)^6 = (x : ZMod 5)^2 by
      rw [show 6 = 4+2 by rfl, pow_add, he,one_mul]]
    ring
  · have h3 : 3 ≤ s := by omega
    have hk := K_high (show Nat.Prime 5 by decide) hg h3 (show 1 ≤ s by omega)
    rw [pow_one 5] at hk
    rw [hk, hx2,hx4,ZMod.natCast_self,zero_pow hg.ne']
    ring

/-- If the first weight passes at a fixed product, every odd s passes there
at the same raw precision, for p ≥ 5 and g > 0. -/
theorem large_row_transfer (hp : p.Prime) (h5 : 5 ≤ p) (hg : 0 < g)
    (ht : t.Coprime p) (hs : Odd s) (H : Row 1 (p^g) p w t) :
    Row s (p^g) p w t := by
  by_cases hw : w = 0
  · intro x _
    rw [hw,pow_zero]
    exact Subsingleton.elim _ _
  obtain ⟨rfl,hT⟩ := first_large hp h5 hg ht (H.down (by omega))
  have hw1 : w = 1 := by
    by_contra he
    exact lift_five hg (H.down (by omega))
  rw [hw1]
  exact at_five hg hs hT

end Detector
