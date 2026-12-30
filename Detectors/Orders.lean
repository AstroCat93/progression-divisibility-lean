import Detectors.Local
import Detectors.Grid

/-!
# Normalization and exact order tests
-/
namespace Detector

variable {A s k p M X e n Q t : ℕ} {B : ℤ}

theorem order_eq (hp : p.Prime) (hn : 0 < n) :
    padicValNat p n = e ↔ p^e ∣ n ∧ ¬p^(e+1) ∣ n := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_dvd_iff_le hn.ne', padicValNat_dvd_iff_le hn.ne']
  omega

theorem order_ge (hp : p.Prime) (hn : 0 < n) :
    e ≤ padicValNat p n ↔ p^e ∣ n := by
  letI : Fact p.Prime := ⟨hp⟩
  exact (padicValNat_dvd_iff_le hn.ne').symm

theorem order_g (hp : p.Prime) (hA : 0 < A) (hs : Odd s) :
    padicValNat p (g s A B X) = e ↔ p^e ∣ g s A B X ∧ ¬p^(e+1) ∣ g s A B X :=
  order_eq hp (g_pos hA hs _ _)

theorem order_joint (hp : p.Prime) (hA : 0 < A) :
    Estar p A B X = e ↔ p^e ∣ joint A B X ∧ ¬p^(e+1) ∣ joint A B X :=
  order_eq hp (joint_pos hA _ _)

theorem cost_two_first : cost 2 1 = 1 :=
  (order_eq Nat.prime_two (den_pos _)).mpr (by decide)

theorem cost_two {s : ℕ} (hs : s ≠ 1) : cost 2 s = 3 := by
  apply (order_eq Nat.prime_two (den_pos _)).mpr
  rw [den, if_neg hs]
  decide

theorem cost_three (s : ℕ) : cost 3 s = 1 := by
  apply (order_eq Nat.prime_three (den_pos _)).mpr
  unfold den
  split <;> decide

theorem cost_large (hp : p.Prime) (h5 : 5 ≤ p) (s : ℕ) : cost p s = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  have h : p ∣ 24 := hd.trans (den_dvd_24 _)
  rw [show 24 = 2^3*3 by decide, hp.dvd_mul] at h
  rcases h with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega

theorem cost_odd (hp : p.Prime) (h2 : p ≠ 2) (s : ℕ) : cost p s = cost p 1 := by
  by_cases h3 : p = 3
  · subst p
    rw [cost_three,cost_three]
  have h5 : 5 ≤ p := by
    have h := hp.two_le
    have h4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
    omega
  rw [cost_large hp h5, cost_large hp h5]

theorem order_of_witness (hp : p.Prime) (hA : 0 < A) (hs : Odd s)
    (hl : p^e ∣ g s A B X) (hn : Tail A B 0 n) (hu : ¬p^(e+1) ∣ b s n) :
    padicValNat p (g s A B X) = e := by
  refine (order_g hp hA hs).mpr ⟨hl, fun h => hu ?_⟩
  rw [g_tail hA hs B X 0] at h
  exact (dvd_g_iff hA hs).mp h _ hn

theorem joint_of_weight (hp : p.Prime) (hA : 0 < A) (hs : Odd s)
    (hl : p^e ∣ joint A B X) (hu : padicValNat p (g s A B X) = e) :
    Estar p A B X = e :=
  (order_joint hp hA).mpr ⟨hl,fun h =>
    ((order_g hp hA hs).mp hu).2 (h.trans (joint_dvd_g hA hs))⟩

theorem eq_by_dvd {m n : ℕ} (hp : p.Prime) (hm : 0 < m) (hn : 0 < n)
    (H : ∀ e, p^e ∣ m ↔ p^e ∣ n) : padicValNat p m = padicValNat p n := by
  apply le_antisymm
  · exact (order_ge hp hn).mpr ((H _).mp pow_padicValNat_dvd)
  · exact (order_ge hp hm).mpr ((H _).mpr pow_padicValNat_dvd)

end Detector
