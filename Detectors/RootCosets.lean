import Detectors.Pairs

/-!
# When and where to include square diagonals

The decidable search for a root uses the full reduced modulus. Local
lifting at two alone would give the wrong selection rule.
-/
namespace Detector
open Finset
variable {A a C U f r h t d w o s x y j z : ℕ}

theorem root_mem : z ∈ roots a o C ↔ z < a ∧ o*(z*z) ≡ C [MOD a] :=
  mem_filter.trans (and_congr mem_range Iff.rfl)

theorem roots_iff (ha : 0 < a) :
    (roots a o C).Nonempty ↔ ∃ z : ℕ, o*(z*z) ≡ C [MOD a] := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,(root_mem.mp hz).2⟩
  · rintro ⟨z,hz⟩
    have he : z % a ≡ z [MOD a] := Nat.mod_mod _ _
    exact ⟨z%a,root_mem.mpr ⟨Nat.mod_lt _ ha,((he.mul he).mul_left _).trans hz⟩⟩

theorem root_cop (hc : C.Coprime a) (he : o*(z*z) ≡ C [MOD a]) : z.Coprime a :=
  Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right z z) o) (he.gcd_eq.trans hc)

theorem root_parity (ha : 0 < a) (hu : a.Coprime 2) (i : ℕ) :
    (roots a (2^(j+2*i)) C).Nonempty ↔ (roots a (2^j) C).Nonempty := by
  rw [roots_iff ha,roots_iff ha]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨2^i*z,?_⟩
    rwa [show 2^j*(2^i*z*(2^i*z)) = 2^(j+2*i)*(z*z) by ring]
  · rintro ⟨z,hz⟩
    obtain ⟨v,_,hv⟩ := inv_rep ha (hu.symm.pow_left i)
    refine ⟨v*z,?_⟩
    rw [show 2^(j+2*i)*(v*z*(v*z)) = (2^i*v)*(2^i*v)*(2^j*(z*z)) by ring]
    simpa only [one_mul] using (hv.mul hv).mul hz

theorem root_cancel (he : x*x ≡ y*y [MOD 2^f]) (hs : (x+y)%4 = 2)
    (hf : 0 < f) : x ≡ y [MOD 2^(f-1)] := by
  obtain ⟨k,hk⟩ : ∃ k, x+y = 2*k := ⟨(x+y)/2,by omega⟩
  have hc := Nat.coprime_two_right.mpr (show Odd k from Nat.odd_iff.mpr (by omega))
  have hh : (x+y)*x ≡ (x+y)*y [MOD 2^f] := by
    rw [add_mul,add_mul,mul_comm y x,add_comm (x*y) (y*y)]
    exact he.add_right _
  rw [hk,mul_assoc,mul_assoc,show 2^f = 2*2^(f-1) by rw [← pow_succ',Nat.sub_add_cancel hf]] at hh
  exact (Nat.ModEq.mul_left_cancel' (by decide) hh).cancel_left_of_coprime (hc.symm.pow_left _)

theorem root_cosets (hx : x.Coprime 2) (hy : y.Coprime 2)
    (he : x*x ≡ y*y [MOD 2^f]) :
    x ≡ y [MOD 2^(stepTwo f)] ∨ x+y ≡ 0 [MOD 2^(stepTwo f)] := by
  have hx' := Nat.prime_two.coprime_iff_not_dvd.mp hx.symm
  have hy' := Nat.prime_two.coprime_iff_not_dvd.mp hy.symm
  by_cases hf : f ≤ 3
  · rw [show stepTwo f = 2 by unfold stepTwo;omega]
    unfold Nat.ModEq
    omega
  rw [show stepTwo f = f-1 by unfold stepTwo;omega]
  by_cases h : (x+y)%4 = 2
  · exact .inl (root_cancel he h (by omega))
  obtain ⟨v,hv⟩ := neg_nat_rep Nat.prime_two f y
  have hv4 := hv.of_dvd (pow_dvd_pow 2 (show 2 ≤ f by omega))
  have hm : (x+v)%4 = 2 := by
    unfold Nat.ModEq at hv4
    omega
  have he' : y*y ≡ v*v [MOD 2^f] := by
    have hv' : (v:ZMod (2^f)) = -y := by
      rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,cast_zero_iff]
      exact Nat.modEq_zero_iff_dvd.mp hv
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,hv',neg_mul_neg]
  exact .inr (((root_cancel (he.trans he') hm (by omega)).add_right y).trans
    (hv.of_dvd (pow_dvd_pow _ (Nat.sub_le _ _))))

theorem step_square (f i : ℕ) :
    (1+2^stepTwo f)^i * (1+2^stepTwo f)^i ≡ 1 [MOD 2^f] := by
  have hf : f ≤ stepTwo f + 1 := by unfold stepTwo; omega
  have hf' : f ≤ stepTwo f + stepTwo f := by unfold stepTwo; omega
  have he : (1+2^stepTwo f)*(1+2^stepTwo f) ≡ 1 [MOD 2^f] := by
    rw [show (1+2^stepTwo f)*(1+2^stepTwo f) =
        1+(2^(stepTwo f+1)+2^(stepTwo f+stepTwo f)) by ring]
    have hd := Nat.modEq_zero_iff_dvd.mpr
      (dvd_add (pow_dvd_pow 2 hf) (pow_dvd_pow 2 hf'))
    simpa only [add_zero] using hd.add_left 1
  rw [← mul_pow]
  simpa only [one_pow] using he.pow i

theorem Tests.diag_at (H : Tests s h a o C (2^w)) (hl : Part 2 a f r)
    (hc : C.Coprime a) (hz : o*(z*z) ≡ C [MOD a])
    (hx : x.Coprime 2) (he : o*(x*x) ≡ C [MOD 2^f]) :
    F s h (x:ZMod (2^w)) = 0 := by
  obtain ⟨v,hv,hv'⟩ := Nat.chineseRemainder (hl.unit.pow_right (f+w)) z x
  have hh : o*(v*v) ≡ C [MOD a] := by
    rw [hl.eq]
    exact (Nat.modEq_and_modEq_iff_modEq_mul (hl.unit.symm.pow_left _)).mp
      ⟨(((hv'.mul hv').mul_left o).of_dvd (pow_dvd_pow _ (by omega))).trans he,
        (((hv.mul hv).mul_left o).trans (hz.of_dvd ⟨_,hl.eq.trans (mul_comm _ _)⟩))⟩
  have hw := hv'.of_dvd (pow_dvd_pow 2 (show w ≤ f+w by omega))
  have hu : v.Coprime (2^w) := hw.gcd_eq.trans (hx.pow_right _)
  rw [← (ZMod.natCast_eq_natCast_iff _ _ _).mpr hw]
  exact H.2 _ ((root_cop hc hh).mul_right hu) hh

end Detector
