import Detectors.NonunitTwo

/-!
# Short recurrences for small common orders

These reductions hold pointwise at each positive input. They allow the
finite upper witnesses to certify universal statements in the weight.
-/
namespace Detector
open Finset
variable {Q n p s e m : ℕ} {c : ℤ}

def SecondRule (n Q : ℕ) (c : ℤ) : Prop :=
  ∀ x y : ℕ, x*y = n → (x:ZMod Q)*(x^2-1 : ZMod Q)*(y^2-1 : ZMod Q)*
    (x^4 + c*x^2 + 1 : ZMod Q) = 0

def FirstRule (n Q m : ℕ) : Prop :=
  ∀ x y : ℕ, x*y = n → (x:ZMod Q)^m*(x^2-1 : ZMod Q)^2*(y^2-1 : ZMod Q) = 0

theorem SecondRule.down {D : ℕ} (H : SecondRule n Q c) (hd : D ∣ Q) : SecondRule n D c := by
  intro x y h
  simpa only [map_mul,map_natCast,map_intCast,map_pow,map_sub,map_one,map_add,map_zero] using
    congrArg (ZMod.castHom hd (ZMod D)) (H x y h)

theorem FirstRule.down {D : ℕ} (H : FirstRule n Q m) (hd : D ∣ Q) : FirstRule n D m := by
  intro x y h
  simpa only [map_mul,map_natCast,map_pow,map_sub,map_one,map_zero] using
    congrArg (ZMod.castHom hd (ZMod D)) (H x y h)

theorem SecondRule.step (H : SecondRule n Q c) (hs : 0 < s) :
    (num (s+4) n:ZMod Q)+c*(num (s+2) n:ZMod Q)+(num s n:ZMod Q) = 0 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simp only [num,Nat.cast_sum,mul_sum,← sum_add_distrib]
  apply sum_eq_zero
  intro z hz
  rw [cast_phi _ hz,cast_phi _ hz,cast_phi _ hz,Nat.succ_eq_add_one a]
  linear_combination (z.1:ZMod Q)^a * H z.1 z.2 (Nat.mem_divisorsAntidiagonal.mp hz).1

theorem FirstRule.step (H : FirstRule n Q m) (hs : m ≤ s) :
    (num (s+2) n:ZMod Q) = (num s n:ZMod Q) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hs
  simp only [num,Nat.cast_sum]
  apply sum_congr rfl
  intro z hz
  rw [cast_phi _ hz,cast_phi _ hz]
  linear_combination (z.1:ZMod Q)^a * H z.1 z.2 (Nat.mem_divisorsAntidiagonal.mp hz).1

theorem SecondRule.run (H : SecondRule n Q c) (hu : IsUnit (c:ZMod Q))
    (h1 : Q ∣ num 1 n) (h5 : Q ∣ num 5 n) (hs : Odd s) : Q ∣ num s n := by
  rw [← cast_zero_iff] at h1 h5 ⊢
  have h3 : (num 3 n:ZMod Q) = 0 := by
    have h := H.step (by decide : 0 < 1)
    rw [show 1+4 = 5 by decide,show 1+2 = 3 by decide,h1,h5,zero_add,add_zero] at h
    exact hu.mul_right_inj.mp (h.trans (mul_zero _).symm)
  obtain ⟨i,rfl⟩ := hs
  suffices ∀ a : ℕ, (num (2*a+1) n:ZMod Q) = 0 ∧ (num (2*a+3) n:ZMod Q) = 0 from
    (this i).1
  intro a
  induction a with
  | zero => exact ⟨h1,h3⟩
  | succ a ih =>
    rw [show 2*(a+1)+1 = 2*a+3 by omega,show 2*(a+1)+3 = 2*a+1+4 by omega]
    refine ⟨ih.2,?_⟩
    have h := H.step (show 0 < 2*a+1 by omega)
    rwa [show 2*a+1+2 = 2*a+3 by omega,ih.1,ih.2,mul_zero,add_zero,add_zero] at h

theorem FirstRule.run (H : FirstRule n Q m) (h0 : Q ∣ num m n) (i : ℕ) :
    Q ∣ num (m+2*i) n := by
  induction i with
  | zero => exact h0
  | succ i ih =>
    rw [← cast_zero_iff,show m+2*(i+1) = m+2*i+2 by omega,H.step (by omega),cast_zero_iff]
    exact ih

theorem FirstRule.from_five (H : FirstRule n Q 3) (h5 : Q ∣ num 5 n)
    (hs : Odd s) (h3 : 3 ≤ s) : Q ∣ num s n := by
  have h0 : Q ∣ num 3 n := by
    rw [← cast_zero_iff,← H.step le_rfl,cast_zero_iff]
    exact h5
  obtain ⟨i,hi⟩ := hs
  rw [show s = 3+2*(i-1) by omega]
  exact H.run h0 _

end Detector
