import Detectors.ExtraSamples
import Detectors.Calculator

/-!
# Exact integer examples for the calculator

Upper bounds use two explicit coefficients per column. Lower bounds use
the infinite-class results. The examples hold even past those two inputs.
-/
namespace Detector
variable {B : ℤ} {C : ℕ}

theorem step16 (X : ℕ) :
    G 6 16 7 X = 512 ∧ G 8 16 7 X = 128 ∧ joint 16 7 X = 128 := by
  have H : Tests 1 1 (2^4) 1 7 (2^10) :=
    sharp_raw (dvd_refl 16) (Nat.ModEq.refl 7) pair_sharp_two (by decide)
  have h : 2^9 ∣ g 1 16 7 X ∧ 2^7 ∣ joint 16 7 X :=
    sharp_lower Nat.prime_two (by decide) (by decide) (by decide) H
      (by rw [cost_two_first]) (by rw [cost_two (by decide)]) X
  have d : joint 16 7 X ∣ g 3 16 7 X := joint_dvd_g (by decide) (by decide)
  have u : g 3 16 7 X ∣ 128 := pair_bound (by decide) (by decide) (n:=39) (m:=119)
      (by unfold Tail;decide) (by unfold Tail;decide) (by decide) X
  exact ⟨Nat.dvd_antisymm (pair_bound (by decide) odd_one (n:=39) (m:=55)
      (by unfold Tail;decide) (by unfold Tail;decide) (by decide) X) h.1,
    Nat.dvd_antisymm u (h.2.trans d),Nat.dvd_antisymm (d.trans u) h.2⟩

theorem even208 (H : Reduced 208 B 8 26 1 C) (hc : C = 7 ∨ C = 11) (X : ℕ) :
    2 ∣ g 1 208 B X := by
  rw [← pow_one 2,single_local H Nat.prime_two (by decide) odd_one,cost_two_first]
  constructor
  · intro x y hx hy _
    have h : ∀ u v : ZMod 4, u^2 = 1 → v^2 = 1 → P 1 8 u v = 0 := by decide
    have hu (z : ℕ) (hz : z.Coprime (26*2^(1+1))) : (z:ZMod 4)^2 = 1 := by
      have he := pow_unit (split_coprime (by decide : 0 < 1+1) hz).2 2
      rwa [show (2^2:ℕ).totient = 2 by decide] at he
    exact h _ _ (hu x hx) (hu y hy)
  · intro z _ he
    have h : ∀ u : ZMod 13, u*u ≠ (C:ZMod 13) := by
      rcases hc with rfl|rfl <;> decide
    exact (no_square_mod (by decide : 13 ∣ 26) h z he).elim

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
theorem bounds208 (hb : B = 56 ∨ B = 88) (X : ℕ) :
    g 1 208 B X ∣ 130 ∧ g 3 208 B X ∣ 5 ∧ g 5 208 B X ∣ 65 := by
  rcases hb with rfl|rfl
  · exact ⟨pair_bound (by decide) odd_one (n:=888) (m:=1096)
        (by unfold Tail;decide) (by unfold Tail;decide) (by decide +kernel) X,
      pair_bound (by decide) (by decide) (n:=888) (m:=1304)
        (by unfold Tail;decide) (by unfold Tail;decide) (by decide +kernel) X,
      pair_bound (by decide) (by decide) (n:=888) (m:=2344)
        (by unfold Tail;decide) (by unfold Tail;decide) (by decide +kernel) X⟩
  · exact ⟨pair_bound (by decide) odd_one (n:=296) (m:=504)
        (by unfold Tail;decide) (by unfold Tail;decide) (by decide +kernel) X,
      pair_bound (by decide) (by decide) (n:=88) (m:=1752)
        (by unfold Tail;decide) (by unfold Tail;decide) (by decide +kernel) X,
      pair_bound (by decide) (by decide) (n:=88) (m:=504)
        (by unfold Tail;decide) (by unfold Tail;decide) (by decide +kernel) X⟩

theorem step208 (hb : B = 56 ∨ B = 88) (X : ℕ) :
    G 6 208 B X = 130 ∧ G 8 208 B X = 5 ∧ G 10 208 B X = 65 ∧ joint 208 B X = 5 := by
  obtain ⟨u,v,w⟩ := bounds208 hb X
  obtain ⟨C,H,hc⟩ : ∃ C : ℕ, Reduced 208 B 8 26 1 C ∧ (C = 7 ∨ C = 11) := by
    rcases hb with rfl|rfl
    · exact ⟨7,⟨by decide,by decide,by decide,rfl,by decide,support8,by decide,by decide⟩,.inl rfl⟩
    exact ⟨11,⟨by decide,by decide,by decide,rfl,by decide,support8,by decide,by decide⟩,.inr rfl⟩
  have h5 : 5^1 ∣ joint 208 B X :=
    (joint_external H (by decide) (by decide) (by decide)).mpr (by decide)
  rw [pow_one] at h5
  have d : joint 208 B X ∣ g 3 208 B X := joint_dvd_g H.pos (by decide)
  have h13 := lower208 H hc X
  have h65 : 65 ∣ g 1 208 B X := (by decide : Nat.Coprime 5 13).mul_dvd_of_dvd_of_dvd
    (h5.trans (joint_dvd_g H.pos odd_one)) h13.1
  exact ⟨Nat.dvd_antisymm u ((by decide : Nat.Coprime 2 65).mul_dvd_of_dvd_of_dvd
      (even208 H hc X) h65),Nat.dvd_antisymm v (h5.trans d),
    Nat.dvd_antisymm w ((by decide : Nat.Coprime 5 13).mul_dvd_of_dvd_of_dvd
      (h5.trans (joint_dvd_g H.pos (by decide : Odd 5))) h13.2),
    Nat.dvd_antisymm (d.trans v) h5⟩

theorem step81 (X : ℕ) : G 10 81 9 X = 3 ∧ G 10 81 36 X = 1 := by
  have h := high81 (by decide : 3 ≤ 5) (by decide) X
  exact ⟨Nat.dvd_antisymm (pair_bound (by decide) (by decide : Odd 5) (n:=90) (m:=333)
      (by unfold Tail;decide) (by unfold Tail;decide) (by decide) X) h.1,
    Nat.eq_one_of_dvd_one (pair_bound (by decide) (by decide : Odd 5) (n:=36) (m:=279)
      (by unfold Tail;decide) (by unfold Tail;decide) (by decide) X)⟩

theorem step288 (X : ℕ) : G 6 288 114 X = 128 ∧ G 8 288 114 X = 16 ∧
    G 10 288 114 X = 32 := by
  obtain ⟨a,b,c⟩ := orders288 X
  exact ⟨Nat.dvd_antisymm (pair_bound (by decide) odd_one (n:=114) (m:=690)
      (by unfold Tail;decide) (by unfold Tail;decide) (by decide) X)
      ((order_g Nat.prime_two (by decide) odd_one).mp a).1,
    Nat.dvd_antisymm (pair_bound (by decide) (by decide : Odd 3) (n:=114) (m:=690)
      (by unfold Tail;decide) (by unfold Tail;decide) (by decide) X)
      ((order_g Nat.prime_two (by decide) (by decide : Odd 3)).mp b).1,
    Nat.dvd_antisymm (pair_bound (by decide) (by decide : Odd 5) (n:=114) (m:=690)
      (by unfold Tail;decide) (by unfold Tail;decide) (by decide) X)
      ((order_g Nat.prime_two (by decide) (by decide : Odd 5)).mp c).1⟩

theorem step512 (X : ℕ) : G 6 512 2 X = 64 ∧ G 8 512 2 X = 32 ∧
    G 10 512 2 X = 16 ∧ joint 512 2 X = 16 := by
  obtain ⟨a,b,_,c⟩ := at512 X
  have u : g 5 512 2 X ∣ 16 := pair_bound (by decide) (by decide) (n:=1026) (m:=2050)
    (by unfold Tail;decide) (by unfold Tail;decide) (by decide +kernel) X
  have d : joint 512 2 X ∣ g 5 512 2 X := joint_dvd_g (by decide) (by decide)
  have h : 16 ∣ joint 512 2 X := ((order_joint Nat.prime_two (by decide)).mp c).1
  exact ⟨Nat.dvd_antisymm (pair_bound (by decide) odd_one (n:=1026) (m:=2050)
      (by unfold Tail;decide) (by unfold Tail;decide) (by decide +kernel) X)
      ((order_g Nat.prime_two (by decide) odd_one).mp a).1,
    Nat.dvd_antisymm (pair_bound (by decide) (by decide : Odd 3) (n:=1026) (m:=2050)
      (by unfold Tail;decide) (by unfold Tail;decide) (by decide +kernel) X)
      ((order_g Nat.prime_two (by decide) (by decide : Odd 3)).mp b).1,
    Nat.dvd_antisymm u (h.trans d),Nat.dvd_antisymm (d.trans u) h⟩

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1700000 in
theorem step96 (X : ℕ) : joint 96 4 X = 3 ∧ joint 96 68 X = 18 := by
  have H : Reduced 96 4 4 24 1 1 :=
    ⟨by decide,by decide,by decide,rfl,by decide,
      fixed_of_power Nat.prime_two (by decide) 2,by decide,by decide⟩
  have H' : Reduced 96 68 4 24 1 17 :=
    ⟨by decide,by decide,by decide,rfl,by decide,
      fixed_of_power Nat.prime_two (by decide) 2,by decide,by decide⟩
  have hz : Generator 3 2 :=
    (candidate_iff Nat.prime_three (by decide)).mp (by decide)
  have l : 3^1 ∣ joint 96 4 X := by
    rw [joint_slots H Nat.prime_three (show Part 3 24 1 8 from ⟨rfl,by decide⟩)
      (show Part 3 1 0 1 from ⟨rfl,by decide⟩) hz,JointPass,Pass,cost_three,cost_three]
    decide +kernel
  have h : 3^2 ∣ joint 96 68 X := by
    rw [joint_slots H' Nat.prime_three (show Part 3 24 1 8 from ⟨rfl,by decide⟩)
      (show Part 3 1 0 1 from ⟨rfl,by decide⟩) hz,JointPass,Pass,cost_three,cost_three]
    decide +kernel
  have hd : 2 ∣ joint 96 68 X :=
    ((order_joint Nat.prime_two H'.pos).mp (small96 X).2).1
  exact ⟨Nat.dvd_antisymm ((joint_dvd_g H.pos odd_one).trans
      (pair_bound H.pos odd_one (n:=4) (m:=100)
        (by unfold Tail; decide) (by unfold Tail;decide) (by decide) X)) l,
    Nat.dvd_antisymm ((joint_dvd_g H'.pos odd_one).trans (pair_bound H'.pos odd_one
      (n:=260) (m:=452) (by unfold Tail;decide) (by unfold Tail;decide) (by decide) X))
        ((by decide : Nat.Coprime 2 (3^2)).mul_dvd_of_dvd_of_dvd hd h)⟩

end Detector
