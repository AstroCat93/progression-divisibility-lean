import Detectors.Transfer
import Detectors.Orders

/-!
# Two weights at the step prime

Proposition 2 and its generalization. No condition that the integer shift be
nonzero or reduced is needed. The restriction on the fixed part U matters.
-/
namespace Detector

variable {p A a U L C s u e X v α : ℕ} {B : ℤ}

theorem test_transfer {g o : ℕ} (hp : p.Prime) (ha : 0 < a)
    (he : 0 < e) (hu : 3 ≤ u) (huo : Odd u)
    (h4 : p = 2 → u%4 = 1 ∨ g ≠ 1 ∨ e ≤ 4)
    (hs : Odd s)
    (H : Tests 1 (p^g) a o C (p^(cost p 1 + e)))
    (J : Tests u (p^g) a o C (p^(cost p u + e))) :
    Tests s (p^g) a o C (p^(cost p s + e)) := by
  by_cases hs1 : s = 1
  · subst s; exact H
  have hs3 : 3 ≤ s := by obtain ⟨i,hi⟩ := hs; omega
  by_cases h2 : p = 2
  · subst p
    rw [cost_two_first] at H
    rw [cost_two (by omega : u ≠ 1)] at J
    rw [cost_two hs1]
    exact dyadic_transfer he ha hs3 hs hu huo (h4 rfl) H J
  rw [cost_odd hp h2 u] at J
  rw [cost_odd hp h2 s]
  apply odd_transfer hp h2 ha (by omega) _ hs3 hs hu H J
  intro h
  subst p
  rw [cost_three]
  omega

theorem two_dvd (h : Reduced A B (p^v) a L C) (hp : p.Prime)
    (hu : 3 ≤ u) (huo : Odd u)
    (h4 : ∀ j, p = 2 → u%4 = 1 ∨ v+j ≠ 1 ∨ e ≤ 4) :
    p^e ∣ joint A B X ↔ p^e ∣ g 1 A B X ∧ p^e ∣ g u A B X := by
  constructor
  · exact fun hd => ⟨hd.trans (joint_dvd_g h.pos odd_one),hd.trans (joint_dvd_g h.pos huo)⟩
  rintro ⟨h1,h2⟩
  by_cases he : e = 0
  · simp [he]
  obtain ⟨d,r,hl⟩ := exists_part hp h.lp
  rw [g_local h hp hl odd_one] at h1
  rw [g_local h hp hl huo] at h2
  rw [joint_local h hp hl]
  intro s hs j hj
  have H := h1 j hj
  have J := h2 j hj
  rw [← pow_add] at H J ⊢
  exact test_transfer hp h.ap (by omega) hu huo (h4 j) hs H J

theorem joint_le_weight (hp : p.Prime) (hA : 0 < A) (hs : Odd s) :
    Estar p A B X ≤ padicValNat p (g s A B X) :=
  (order_ge hp (g_pos hA hs _ _)).mpr
    (pow_padicValNat_dvd.trans (joint_dvd_g hA hs))

theorem two_min (h : Reduced A B (p^v) a L C) (hp : p.Prime)
    (hu : 3 ≤ u) (huo : Odd u) (hu4 : u%4 = 1) :
    Estar p A B X = min (padicValNat p (g 1 A B X)) (padicValNat p (g u A B X)) := by
  apply le_antisymm (le_min (joint_le_weight hp h.pos odd_one) (joint_le_weight hp h.pos huo))
  apply (order_ge hp (joint_pos h.pos B X)).mpr
  rw [two_dvd h hp hu huo (fun _ _ => .inl hu4)]
  exact ⟨(order_ge hp (g_pos h.pos odd_one _ _)).mp (min_le_left _ _),
    (order_ge hp (g_pos h.pos huo _ _)).mp (min_le_right _ _)⟩

/-- The supplement's extension when the fixed part has no other prime divisor. -/
theorem two_weights_reduced (h : Reduced A B (p^v) a L C) (hp : p.Prime) (i : ℕ) :
    Estar p A B X = min (E p 6 A B X) (E p (10+4*i) A B X) := by
  unfold E G
  exact two_min h hp (by omega : 3 ≤ 10+4*i-5) ⟨2+2*i,by omega⟩ (by omega)

/-- All even weights 10,14,18,... work as the companion to 6. -/
theorem two_weights_family (hp : p.Prime) (α : ℕ) (B : ℤ) (X i : ℕ) :
    Estar p (p^α) B X = min (E p 6 (p^α) B X) (E p (10+4*i) (p^α) B X) := by
  obtain ⟨U,a,L,C,h⟩ := exists_reduced (pow_pos hp.pos α) B
  obtain ⟨v,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp (show U ∣ p^α from ⟨_,h.step⟩)
  exact two_weights_reduced h hp i

/-- Proposition 2, valid even for α=0. -/
theorem two_weights (hp : p.Prime) (α : ℕ) (B : ℤ) (X : ℕ) :
    Estar p (p^α) B X = min (E p 6 (p^α) B X) (E p 10 (p^α) B X) :=
  two_weights_family hp α B X 0

end Detector
