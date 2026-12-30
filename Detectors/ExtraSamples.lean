import Detectors.Smallest

/-!
# Additional exact numerical witnesses
-/
namespace Detector
variable {n a s X i : ℕ}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem twelve_samples :
    (∀ u : Fin 63, direct 7 (2+512*u.1) % 64 = 0) ∧ direct 7 (2*127^2) % 64 = 32 := by
  decide +kernel

theorem twelve_first (X : ℕ) :
    E 2 12 512 2 X = 5 ∧ (∀ i < 63, 64 ∣ b 7 (2+512*i)) ∧ b 7 (2*127^2) % 64 = 32 := by
  obtain ⟨hl,hh⟩ := twelve_samples
  rw [direct_eq (by decide)] at hh
  refine ⟨?_,?_,hh⟩
  · apply order_of_witness Nat.prime_two (by decide) (by decide : Odd 7)
      (at512_three (by decide) X) (n := 2*127^2) (by unfold Tail;decide)
    intro h
    have : b 7 (2*127^2) % 64 = 0 := Nat.mod_eq_zero_of_dvd h
    omega
  intro i hi
  have h := hl ⟨i,hi⟩
  rw [direct_eq (by omega)] at h
  exact Nat.dvd_iff_mod_eq_zero.mpr h

theorem nonunit11 (X : ℕ) : E 11 114 14641 11 X = 2 := by
  have h := nonunit_odd (by decide : Nat.Prime 11) (by decide) (by decide : 0 < 1)
    (by decide : 0 < 3) (by decide : Nat.Coprime 1 11) (B:=11) (by decide)
    (by decide : Odd 109) X
  have he : padicValNat 11 (109+1) = 1 :=
    (order_eq (by decide) (by decide)).mpr (by decide)
  unfold oddOrder liftLambda stripP at h
  rw [he] at h
  exact h.trans (by decide)

theorem deep3 (X : ℕ) : E 3 40 2187 3 X = 5 := by
  have h := nonunit_odd Nat.prime_three (by decide) (by decide : 0 < 1)
    (by decide : 0 < 6) (by decide : Nat.Coprime 1 3) (B:=3) (by decide)
    (by decide : Odd 35) X
  have he : padicValNat 3 (35+1) = 2 :=
    (order_eq Nat.prime_three (by decide)).mpr (by decide)
  unfold oddOrder liftLambda stripP at h
  rw [he] at h
  exact h.trans (by decide)

theorem deep5 (X : ℕ) : E 5 54 3125 5 X = 4 := by
  have h := nonunit_odd (by decide : Nat.Prime 5) (by decide) (by decide : 0 < 1)
    (by decide : 0 < 4) (by decide : Nat.Coprime 1 5) (B:=5) (by decide)
    (by decide : Odd 49) X
  have he : padicValNat 5 (49+1) = 2 :=
    (order_eq (by decide) (by decide)).mpr (by decide)
  unfold oddOrder liftLambda stripP at h
  rw [he] at h
  exact h.trans (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem deep_upper :
    (b 35 2190).gcd (b 35 1589952) = 243 ∧
    (b 49 62505).gcd (b 49 1946880) = 625 := by
  rw [← direct_eq (by decide : 0 < 2190),
    ← scan_eq (by decide : 0 < 1589952) (by decide : 1589952 < 1270*1270),
    ← scan_eq (by decide : 0 < 62505) (by decide : 62505 < 251*251),
    ← scan_eq (by decide : 0 < 1946880) (by decide : 1946880 < 1400*1400)]
  decide +kernel

theorem deep_exact (X : ℕ) : G 40 2187 3 X = 243 ∧ G 54 3125 5 X = 625 := by
  have h (p t A v n m : ℕ) (B : ℤ) (hp : p.Prime) (ha : 0 < A) (ho : Odd t)
      (hl : padicValNat p (g t A B X) = v) (hn : Tail A B 0 n) (hm : Tail A B 0 m)
      (he : (b t n).gcd (b t m) = p^v) : g t A B X = p^v := by
    apply Nat.dvd_antisymm
    · rw [g_tail ha ho _ X 0,← he]
      have hd := (dvd_g_iff (B:=B) (X:=0) ha ho).mp (dvd_refl _)
      exact Nat.dvd_gcd (hd n hn) (hd m hm)
    exact ((order_g hp ha ho).mp hl).1
  exact ⟨h 3 35 2187 5 2190 1589952 3 Nat.prime_three (by decide) (by decide) (deep3 X)
      (by unfold Tail;decide) (by unfold Tail;decide) deep_upper.1,
    h 5 49 3125 4 62505 1946880 5 (by decide) (by decide) (by decide) (deep5 X)
      (by unfold Tail;decide) (by unfold Tail;decide) deep_upper.2⟩

theorem pair_bound {A c n m : ℕ} {B : ℤ} (ha : 0 < A) (hs : Odd s)
    (hn : Tail A B 0 n) (hm : Tail A B 0 m)
    (hh : Nat.gcd (direct s n) (direct s m) = c) (X : ℕ) : g s A B X ∣ c := by
  rw [direct_eq hn.1,direct_eq hm.1] at hh
  rw [← hh,g_tail ha hs _ X 0]
  have hd := (dvd_g_iff (B:=B) (X:=0) ha hs).mp (dvd_refl _)
  exact Nat.dvd_gcd (hd n hn) (hd m hm)

theorem exact81 (X : ℕ) : G 6 81 9 X = 1 ∧ G 6 81 36 X = 3 := by
  have h := (first81 X).2.1
  have hl : 3 ∣ g 1 81 36 X := ((order_g Nat.prime_three (by decide) odd_one).mp h).1
  exact ⟨Nat.eq_one_of_dvd_one (pair_bound (by decide) odd_one (n:=9) (m:=576)
    (by unfold Tail;decide) (by unfold Tail;decide) (by decide) X),
    Nat.dvd_antisymm (pair_bound (by decide) odd_one (n:=36) (m:=279)
      (by unfold Tail;decide) (by unfold Tail;decide) (by decide) X) hl⟩

theorem step56_lower (X : ℕ) : 7 ∣ g 5 56 28 X := by
  have H : Reduced 56 28 4 2 7 7 := by
    exact ⟨by decide,by decide,by decide,rfl,by decide,
      fixed_of_power Nat.prime_two (dvd_refl _) 2,by decide,by decide⟩
  rw [dvd_g_iff H.pos (by decide)]
  intro n hn
  obtain ⟨_,v,_,rfl,he,hd⟩ := H.index.mp hn
  have hc : Nat.Coprime 4 v := ((show v.Coprime 2 from he.gcd_eq.trans (by decide)).symm.pow_left 2)
  have h7 : (v:ZMod 7) = 0 := (cast_zero_iff _ _).mpr hd
  rw [← pow_one 7,b_pp (by decide) (by decide : Odd 5),cost_large (by decide) (by decide),
    zero_add,pow_one,← cast_zero_iff,cast_num]
  have hs5 : (sigma 5 4:ZMod 7) = 0 := by decide
  have hs7 : (sigma 7 4:ZMod 7) = 0 := by decide
  rw [moment_zero,moment_s2 (by decide),moment_zero,moment_shift]
  simp only [sigma_mul _ hc,Nat.cast_mul,Nat.cast_pow,hs5,hs7,h7,mul_zero,zero_mul,
    zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero]

theorem step56 (X : ℕ) : G 10 56 28 X = 7 ∧ G 10 8 28 X = 1 := by
  exact ⟨Nat.dvd_antisymm (pair_bound (by decide) (by decide : Odd 5) (n:=420) (m:=588)
      (by unfold Tail;decide) (by unfold Tail;decide) (by decide) X) (step56_lower X),
    Nat.eq_one_of_dvd_one (pair_bound (by decide) (by decide : Odd 5) (n:=4) (m:=12)
      (by unfold Tail;decide) (by unfold Tail;decide) (by decide) X)⟩

end Detector
