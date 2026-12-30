import Detectors.Failure
import Detectors.Prefix

/-!
# The first four weights and the full gcd at step 2048
-/
namespace Detector
open Finset
variable {A a C X s : ℕ} {B : ℤ}

theorem short_odd (hs : Odd s) (h : s ≤ 9) :
    s = 1 ∨ s = 3 ∨ s = 5 ∨ s = 7 ∨ s = 9 := by
  obtain ⟨i,hi⟩ := hs
  omega

theorem factor2047 (hs : Odd s) (h : s ≤ 9) : 2047 ∣ sigma s 1024 := by
  rw [show 1024 = 2^10 by decide,sigma_pp _ Nat.prime_two]
  rcases short_odd hs h with rfl|rfl|rfl|rfl|rfl <;> decide

theorem lower2047 (H : Reduced A B 1024 a 1 C) (hs : Odd s) (h : s ≤ 7) (X : ℕ) :
    2047 ∣ g s A B X := by
  have hh : Coordinates s 1024 2047 := by
    rw [coordinates_iff hs,dvd_gamma]
    refine ⟨factor2047 hs (by omega),factor2047 (hs.add_even even_two) (by omega),fun hn =>
      dvd_mul_of_dvd_right (factor2047 ?_ (by omega)) _⟩
    obtain ⟨i,hi⟩ := hs
    exact ⟨i-1,by omega⟩
  apply (dvd_g_iff H.pos hs).mpr
  intro n hn
  obtain ⟨_,v,_,rfl,he,_⟩ := H.index.mp hn
  have hc := H.fixed.coprime (show v.Coprime a from he.gcd_eq.trans H.cop)
  have hd : 2047 ∣ num s (1024*v) := by
    obtain ⟨h1,h2,h3,h4⟩ := hh
    rw [← cast_zero_iff,cast_num]
    simp only [moment_mul _ _ hc,Nat.cast_mul,(cast_zero_iff _ _).mpr h1,
      (cast_zero_iff _ _).mpr h2,(cast_zero_iff _ _).mpr h3,(cast_zero_iff _ _).mpr h4,
      zero_mul,sub_zero,add_zero]
  rw [← den_mul_b hs] at hd
  exact (Nat.Coprime.of_dvd_right (den_dvd_24 s)
    (by decide : Nat.Coprime 2047 24)).dvd_of_dvd_mul_left hd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
theorem upper_values2048 (hs : Odd s) (h : s ≤ 9) :
    Nat.gcd (b s 1024) (b s (1024*9)) = if s = 9 then 1 else 2047 := by
  have aux (n : ℕ) :
      b s n = ((moment s 0 n:ℤ)-moment s 2 n-moment (s+2) 0 n+moment (s+2) 2 n).toNat / den s := by
    rw [← cast_num,Int.toNat_natCast];rfl
  rw [aux,aux]
  simp only [moment_mul _ _ (by decide : Nat.Coprime 1024 9)]
  simp only [show 1024 = 2^10 by decide,show 9 = 3^2 by decide,
    moment_pp _ _ Nat.prime_two,moment_pp _ _ Nat.prime_three]
  rcases short_odd hs h with rfl|rfl|rfl|rfl|rfl <;> decide

theorem example2048 (hs : Odd s) (h : s ≤ 9) (X : ℕ) :
    g s 2048 1024 X = if s = 9 then 1 else 2047 := by
  have H : Reduced 2048 1024 1024 2 1 1 := by
    have he : Reduced (2^(10+1)) ((2^10*1:ℕ):ℤ) (2^10) (2^1) 1 1 :=
      pure_reduction Nat.prime_two (by decide) (by decide) _
    norm_num at he
    exact he
  have hh := (dvd_g_iff H.pos (B := 1024) (X := 0) hs).mp (dvd_refl _)
  rw [g_tail H.pos hs _ X 0]
  apply Nat.dvd_antisymm
  · rw [← upper_values2048 hs h]
    exact Nat.dvd_gcd (hh 1024 (by unfold Tail;decide)) (hh (1024*9) (by unfold Tail;decide))
  split
  · exact one_dvd _
  · rename_i hn
    obtain ⟨i,hi⟩ := hs
    exact lower2047 H ⟨i,hi⟩ (by omega) _

theorem four_weights_2048 (X : ℕ) :
    G 6 2048 1024 X = 2047 ∧ G 8 2048 1024 X = 2047 ∧
    G 10 2048 1024 X = 2047 ∧ G 12 2048 1024 X = 2047 ∧
    G 14 2048 1024 X = 1 ∧ joint 2048 1024 X = 1 := by
  have h : g 9 2048 1024 X = 1 := example2048 (by decide : Odd 9) le_rfl X
  exact ⟨example2048 (by decide : Odd 1) (by decide) X,
    example2048 (by decide : Odd 3) (by decide) X,example2048 (by decide : Odd 5) (by decide) X,
    example2048 (by decide : Odd 7) (by decide) X,h,
    Nat.eq_one_of_dvd_one ((joint_dvd_g (by decide : 0 < 2048) (by decide : Odd 9)).trans
      (dvd_of_eq h))⟩

end Detector
