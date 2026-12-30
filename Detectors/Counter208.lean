import Detectors.Orders

/-!
# The supplement's two counterexamples at step 208

The lower bounds are universal, obtained from the exact local criterion.
One coefficient supplies each upper bound, valid also for every later tail.
No minimality claim is needed for the counterexamples.
-/
namespace Detector

theorem fixed_of_power {p a : ℕ} (hp : p.Prime) (ha : p ∣ a) (v : ℕ) :
    Supported (p^v) a := by
  intro q hq hd
  rcases hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hd) with he | he
  · exact (hq.ne_one he).elim
  · rwa [he]

theorem support8 : Supported 8 26 := fixed_of_power Nat.prime_two (by decide) 3

theorem prime13 : Nat.Prime 13 := by decide

set_option maxHeartbeats 1600000 in
theorem pairs208 : ∀ x y : ZMod 13, x*y = 7 ∨ x*y = 11 →
    P 1 8 x y = 0 ∧ P 5 8 x y = 0 := by decide

theorem lower208 {B : ℤ} {C : ℕ} (H : Reduced 208 B 8 26 1 C)
    (hC : C = 7 ∨ C = 11) (X : ℕ) :
    13 ∣ g 1 208 B X ∧ 13 ∣ g 5 208 B X := by
  have haux (s : ℕ) (hs : Odd s) (he : s = 1 ∨ s = 5) : 13 ∣ g s 208 B X := by
    rw [← pow_one 13, single_local H prime13 (by decide) hs,
      cost_large prime13 (by decide), zero_add, pow_one]
    apply Tests.of_odd (by decide)
    intro x y _ _ hxy
    rw [one_mul] at hxy
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (hxy.of_dvd (show 13 ∣ 26 by decide))
    rw [Nat.cast_mul] at hm
    have ht : (x : ZMod 13)*y = 7 ∨ (x : ZMod 13)*y = 11 := by
      rcases hC with rfl | rfl
      · left; simpa only [Nat.cast_ofNat] using hm
      · right; simpa only [Nat.cast_ofNat] using hm
    rcases he with rfl | rfl
    · exact (pairs208 _ _ ht).1
    · exact (pairs208 _ _ ht).2
  exact ⟨haux _ odd_one (.inl rfl), haux 5 (by decide) (.inr rfl)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem residues208 :
    b 1 56 % 169 = 26 ∧ b 5 56 % 169 = 39 ∧ b 3 56 % 13 = 5 ∧
    b 1 88 % 169 = 130 ∧ b 5 88 % 169 = 143 ∧ b 3 920 % 13 = 7 := by decide

theorem counter208 {B : ℤ} (hb : B = 56 ∨ B = 88) (X : ℕ) :
    E 13 6 208 B X = 1 ∧ E 13 10 208 B X = 1 ∧
      E 13 8 208 B X = 0 ∧ Estar 13 208 B X = 0 := by
  obtain ⟨h1,h5,h3,h1',h5',h3'⟩ := residues208
  have H : (13 ∣ g 1 208 B X ∧ 13 ∣ g 5 208 B X) ∧
      ∃ n m, Tail 208 B 0 n ∧ Tail 208 B 0 m ∧
      b 1 n % 169 ≠ 0 ∧ b 5 n % 169 ≠ 0 ∧ b 3 m % 13 ≠ 0 := by
    rcases hb with rfl | rfl
    · have h : Reduced 208 56 8 26 1 7 :=
        ⟨by decide,by decide,by decide,rfl,by decide,support8,by decide,by decide⟩
      exact ⟨lower208 h (.inl rfl) X,56,56,by unfold Tail; decide,by unfold Tail; decide,
        by rw [h1]; decide,by rw [h5]; decide,by rw [h3]; decide⟩
    · have h : Reduced 208 88 8 26 1 11 :=
        ⟨by decide,by decide,by decide,rfl,by decide,support8,by decide,by decide⟩
      exact ⟨lower208 h (.inr rfl) X,88,920,by unfold Tail; decide,by unfold Tail; decide,
        by rw [h1']; decide,by rw [h5']; decide,by rw [h3']; decide⟩
  obtain ⟨⟨hl,hl'⟩,n,m,hn,hm,h6,h10,h8⟩ := H
  have ha : 0 < 208 := by decide
  have hv : padicValNat 13 (g 3 208 B X) = 0 :=
    order_of_witness prime13 ha (by decide) (one_dvd _) hm
      (fun d => h8 (Nat.mod_eq_zero_of_dvd d))
  exact ⟨order_of_witness prime13 ha odd_one hl hn (fun d => h6 (Nat.mod_eq_zero_of_dvd d)),
    order_of_witness prime13 ha (show Odd 5 by decide) hl' hn
      (fun d => h10 (Nat.mod_eq_zero_of_dvd d)), hv,
    joint_of_weight prime13 ha (show Odd 3 by decide) (one_dvd _) hv⟩

end Detector
