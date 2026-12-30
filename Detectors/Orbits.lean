import Detectors.Lifting

/-!
# Covering every permitted local argument by geometric progressions
-/
namespace Detector

variable {p z f t w x u a m n : ℕ}

theorem orbit_inj (hc : z.Coprime m)
    (hp : ∀ t : ℕ, z^t ≡ 1 [MOD m] ↔ n ∣ t)
    {i j : Fin n} (h : z^i.val ≡ z^j.val [MOD m]) : i = j := by
  have step (i j : Fin n) (hij : i < j) (he : z^i.val ≡ z^j.val [MOD m]) : False := by
    have hi : i.val < j.val := hij
    have hz : z^i.val * z^(j.val-i.val) ≡ z^i.val * 1 [MOD m] := by
      rw [← pow_add,Nat.add_sub_of_le hi.le,mul_one]
      exact he.symm
    have hn := (hp _).mp (hz.cancel_left_of_coprime (hc.pow_left _).symm)
    have := Nat.le_of_dvd (by omega : 0 < j.val-i.val) hn
    omega
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (step i j h' h).elim
  · exact h'
  · exact (step j i h' h.symm).elim

theorem Principal.orbit (H : Principal p z f) (hp : p.Prime) (w : ℕ)
    (hx : x ≡ 1 [MOD p^f]) : ∃ i : ℕ, z^i ≡ x [MOD p^w] := by
  let m := p^(w+f)
  have hm : 0 < m := pow_pos hp.pos _
  have hd : p^f ∣ m := pow_dvd_pow _ (by omega : f ≤ w+f)
  let r (u : ℕ) : Fin (p^w) := ⟨u % m / p^f, by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _),← pow_add]
    exact Nat.mod_lt _ hm⟩
  have inj (x y : ℕ) (hx : x ≡ 1 [MOD p^f]) (hy : y ≡ 1 [MOD p^f]) (hr : r x = r y) :
      x ≡ y [MOD m] := by
    have he : x % m / p^f = y % m / p^f := congrArg Fin.val hr
    change x % m = y % m
    exact (Nat.div_add_mod (x % m) (p^f)).symm.trans (by
      rw [he,Nat.mod_mod_of_dvd _ hd,show x % p^f = y % p^f from hx.trans hy.symm,
        ← Nat.mod_mod_of_dvd y hd,Nat.div_add_mod])
  have hc (i : ℕ) : z^i ≡ 1 [MOD p^f] := by simpa only [one_pow] using (H.cong hp).pow i
  let F : Fin (p^w) → Fin (p^w) := fun i => r (z^i.val)
  have hi : Function.Injective F := by
    intro i j he
    apply orbit_inj ((H.cop hp).pow_right (w+f)) _ (inj _ _ (hc _) (hc _) he)
    intro t
    rw [principal_cong_iff H hp,Nat.add_sub_cancel]
  obtain ⟨i,hi'⟩ := Finite.surjective_of_injective hi (r x)
  exact ⟨i.val,(inj _ _ (hc _) hx hi').of_dvd (pow_dvd_pow _ (by omega : w ≤ w+f))⟩

theorem Generator.field (H : Generator p z) (hp : p.Prime) (h2 : p ≠ 2)
    (hx : x.Coprime p) : ∃ i : ℕ, z^i ≡ x [MOD p] := by
  let r (u : ℕ) : Fin (p-1) := ⟨u % p - 1, by
    have := Nat.mod_lt u hp.pos
    have := hp.two_le
    omega⟩
  let F : Fin (p-1) → Fin (p-1) := fun i => r (z^i.val)
  have inj (x y : ℕ) (hx : x.Coprime p) (hy : y.Coprime p) (hr : r x = r y) :
      x ≡ y [MOD p] := by
    have he : x % p - 1 = y % p - 1 := congrArg Fin.val hr
    have hh := mt Nat.dvd_of_mod_eq_zero (hp.coprime_iff_not_dvd.mp hx.symm)
    have hh' := mt Nat.dvd_of_mod_eq_zero (hp.coprime_iff_not_dvd.mp hy.symm)
    unfold Nat.ModEq
    omega
  have hi : Function.Injective F := fun _ _ he =>
    orbit_inj H.cop (H.period h2) (inj _ _ (H.cop.pow_left _) (H.cop.pow_left _) he)
  obtain ⟨i,hi'⟩ := Finite.surjective_of_injective hi (r x)
  exact ⟨i.val,inj _ _ (H.cop.pow_left _) hx hi'⟩

theorem Principal.translate (H : Principal p z f) (hp : p.Prime) (w : ℕ)
    (hu : u.Coprime p) (hx : x ≡ u [MOD p^f]) :
    ∃ i : ℕ, u*z^i ≡ x [MOD p^w] := by
  obtain ⟨v,_,hv⟩ := inv_rep (pow_pos hp.pos (w+f)) (hu.pow_right _)
  have hv' := hv.of_dvd (pow_dvd_pow p (show f ≤ w+f by omega))
  have hv'' := hv.of_dvd (pow_dvd_pow p (show w ≤ w+f by omega))
  obtain ⟨i,hi⟩ := H.orbit hp w ((hx.mul_right v).trans hv')
  refine ⟨i,(hi.mul_left u).trans ?_⟩
  rw [mul_left_comm]
  simpa only [mul_one] using hv''.mul_left x

theorem neg_nat_rep (hp : p.Prime) (w x : ℕ) :
    ∃ y : ℕ, y + x ≡ 0 [MOD p^w] := by
  have h := Nat.le_mul_of_pos_left x (pow_pos hp.pos w)
  exact ⟨p^w*x-x,by rw [Nat.sub_add_cancel h,Nat.modEq_zero_iff_dvd]; exact dvd_mul_right _ _⟩

theorem signed_translate (H : Principal 2 z f) (w : ℕ)
    (hu : u.Coprime 2) (hx : x ≡ u [MOD 2^f] ∨ x+u ≡ 0 [MOD 2^f]) :
    ∃ i : ℕ, (x:ZMod (2^w)) = u*(z:ZMod (2^w))^i ∨
      (x:ZMod (2^w)) = -(u*(z:ZMod (2^w))^i) := by
  rcases hx with h|h
  · obtain ⟨i,hi⟩ := H.translate Nat.prime_two w hu h
    exact ⟨i,Or.inl (by simpa only [Nat.cast_mul,Nat.cast_pow] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hi.symm)⟩
  obtain ⟨y,hy⟩ := neg_nat_rep Nat.prime_two (w+f) x
  have hy' := hy.of_dvd (pow_dvd_pow 2 (show f ≤ w+f by omega))
  have hy'' := hy.of_dvd (pow_dvd_pow 2 (show w ≤ w+f by omega))
  rw [add_comm] at h
  obtain ⟨i,hi⟩ := H.translate Nat.prime_two w hu ((hy'.trans h.symm).add_right_cancel' x)
  refine ⟨i,Or.inr ?_⟩
  rw [← Nat.cast_pow,← Nat.cast_mul,(ZMod.natCast_eq_natCast_iff _ _ _).mpr hi,
    eq_neg_iff_add_eq_zero,add_comm,← Nat.cast_add,cast_zero_iff]
  exact Nat.modEq_zero_iff_dvd.mp hy''

theorem Generator.orbit (H : Generator p z) (hp : p.Prime) (w : ℕ) (hx : x.Coprime p) :
    ∃ i : ℕ, (x:ZMod (p^w)) = (z:ZMod (p^w))^i ∨
      p = 2 ∧ (x:ZMod (p^w)) = -(z:ZMod (p^w))^i := by
  by_cases h2 : p = 2
  · subst p
    have he : x ≡ 1 [MOD 2^2] ∨ x+1 ≡ 0 [MOD 2^2] := by
      have hd := Nat.prime_two.coprime_iff_not_dvd.mp hx.symm
      unfold Nat.ModEq
      omega
    have hh := signed_translate (principal_one_add Nat.prime_two (by decide : 0 < 2)
      (fun _ => le_rfl)) w (Nat.coprime_one_left 2) he
    rw [H.two rfl]
    simpa only [Nat.cast_one,one_mul,true_and,eq_self] using hh
  obtain ⟨i,hi⟩ := H.field hp h2 hx
  have hv : x ≡ z^i [MOD p^1] := by rw [pow_one]; exact hi.symm
  obtain ⟨l,hl⟩ := (H.lift h2).translate hp w (H.cop.pow_left i) hv
  refine ⟨i+(p-1)*l,Or.inl ?_⟩
  rw [← Nat.cast_pow,pow_add,pow_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hl.symm

end Detector
