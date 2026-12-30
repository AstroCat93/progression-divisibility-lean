import Detectors.Large

/-!
# Separating the four coordinates away from 6a

Sign change in the second variable isolates the ordered half. Two values
of each variable then suffice. This avoids a choice of primitive root.
-/
namespace Detector

variable {R : Type*} [CommRing R] {s a h o C p w : ℕ}

/-- The four coordinate divisibilities tested together. -/
def Coordinates (s h Q : ℕ) : Prop :=
  Q ∣ moment s 0 h ∧ Q ∣ moment s 2 h ∧
  Q ∣ moment (s+2) 0 h ∧ Q ∣ moment (s+2) 2 h

theorem Coordinates.tests {Q : ℕ} (H : Coordinates s h Q) :
    Tests s h a o C Q := by
  obtain ⟨h1,h2,h3,h4⟩ := H
  have aux (x y : ZMod Q) : W s h x y = 0 := by
    simp only [W,(cast_zero_iff _ _).mpr h1,(cast_zero_iff _ _).mpr h2,
      (cast_zero_iff _ _).mpr h3,(cast_zero_iff _ _).mpr h4,zero_mul,sub_zero,add_zero]
  exact ⟨fun x y _ _ _ => by rw [P,aux,aux,add_zero], fun z _ _ => aux _ _⟩

theorem P_flip (hs : Odd s) (h : ℕ) (x y : R) :
    P s h x y + P s h x (-y) = 2 * W s h x y := by
  unfold P W
  rw [hs.neg_pow, (show Odd (s+2) from hs.add_even even_two).neg_pow]
  ring

theorem extract_four (hs : Odd s) (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (H : ∀ x y : R, IsUnit x → IsUnit y → P s h x y = 0) :
    (moment s 0 h : R) = 0 ∧ (moment s 2 h : R) = 0 ∧
      (moment (s+2) 0 h : R) = 0 ∧ (moment (s+2) 2 h : R) = 0 := by
  let A : R := moment s 0 h
  let B : R := moment s 2 h
  let D : R := moment (s+2) 0 h
  let E : R := moment (s+2) 2 h
  have aux (x y : R) (hx : IsUnit x) (hy : IsUnit y) :
      A - B*y^2 - D*x^2 + E*x^2*y^2 = 0 := by
    have hP := P_flip hs h x y
    rw [H _ _ hx hy,H _ _ hx hy.neg,add_zero] at hP
    apply (h2.mul (hx.pow s)).mul_right_inj.mp
    rw [mul_zero]
    unfold A B D E
    unfold W at hP
    linear_combination -hP
  have h11 := aux 1 1 isUnit_one isUnit_one
  have h12 := aux 1 2 isUnit_one h2
  have h21 := aux 2 1 h2 isUnit_one
  have h22 := aux 2 2 h2 h2
  have hE : E = 0 := by
    apply (h3.mul h3).mul_right_inj.mp
    rw [mul_zero]
    linear_combination h22-h21-h12+h11
  have hD : D = 0 := by
    apply h3.mul_right_inj.mp
    rw [mul_zero]
    linear_combination h11-h21+3*hE
  have hB : B = 0 := by
    apply h3.mul_right_inj.mp
    rw [mul_zero]
    linear_combination h11-h12+3*hE
  have hA : A = 0 := by linear_combination h11+hB+hD-hE
  exact ⟨hA,hB,hD,hE⟩

theorem Tests.free_pair (H : Tests s h a o C (p^w)) (hp : p.Prime)
    (ha : 0 < a) (hpa : ¬p ∣ a) (ho : o.Coprime a) (hc : C.Coprime a)
    (x y : ZMod (p^w)) (hx : IsUnit x) (hy : IsUnit y) :
    P s h x y = 0 := by
  by_cases hw : w = 0
  · subst w
    haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  letI : NeZero (p^w) := ⟨(pow_pos hp.pos _).ne'⟩
  have aux (z : ZMod (p^w)) (hz : IsUnit z) : z.val.Coprime p := by
    rw [← Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hw),← ZMod.isUnit_iff_coprime,
      ZMod.natCast_zmod_val]
    exact hz
  have hx' := aux x hx
  have hy' := aux y hy
  have he := H.K_free hp ha hpa ho hc (Nat.coprime_mul_iff_left.mpr ⟨hx',hy'⟩) hx'
  simpa only [ZMod.natCast_zmod_val] using pair_of_K (hx'.pow_right _) he

theorem Tests.extract (H : Tests s h a o C (p^w)) (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : 0 < a) (hpa : ¬p ∣ a) (ho : o.Coprime a) (hc : C.Coprime a)
    (hs : Odd s) : Coordinates s h (p^w) := by
  have h2 : IsUnit (2:ZMod (p^w)) := by
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 2 (p^w)).mpr
      ((small_unit hp (by decide) (by omega)).pow_right _)
  have h3 : IsUnit (3:ZMod (p^w)) := by
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 3 (p^w)).mpr
      ((small_unit hp (by decide) (by omega)).pow_right _)
  simpa only [Coordinates,cast_zero_iff] using extract_four hs h2 h3 (H.free_pair hp ha hpa ho hc)

end Detector
