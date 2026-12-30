import Detectors.TieTables

/-!
# The lift parameter lambda of Theorem 3(ii)
-/
namespace Detector
variable {p m s g w t r u : ℕ}

def liftSize (p t r u : ℕ) :=
  if p = 3 then 2 + min t r + (if t = r then gainThree u else 0)
  else if p = 5 then 1 + min t r + (if t = r then gainFive u else 0)
  else min (1+t) r

def stripP (p m : ℕ) := m / p ^ padicValNat p m

def liftLambda (p m r : ℕ) := liftSize p (padicValNat p m) r (stripP p m)

theorem stripP_eq (p m : ℕ) : m = p^padicValNat p m * stripP p m :=
  (Nat.mul_div_cancel' pow_padicValNat_dvd).symm

theorem stripP_even (ho : Odd s) : ∃ v, stripP 5 (s+1) = 2*v := by
  have hd := ho.add_one.two_dvd
  rw [stripP_eq 5 (s+1)] at hd
  exact (Nat.prime_two.dvd_mul.mp hd).resolve_left fun h =>
    (by decide : ¬2 ∣ 5) (Nat.prime_two.dvd_of_dvd_pow h)

theorem liftSize_lt (hp : 3 ≤ p) (h4 : p ≠ 4) (hs : 3 ≤ s) (ho : Odd s)
    (hr : 2 ≤ r) (ht : p^t ∣ s+1) : liftSize p t r u < s := by
  have h : 3^t ≤ s+1 := le_trans (Nat.pow_le_pow_left hp t) (Nat.le_of_dvd (by omega) ht)
  have he : t ≤ 1 ∧ s ≥ 5 ∨ t = 0 ∨ t+4 < s := by
    by_cases hh : s < 7
    · have h1 : t < 2 := by
        by_contra! ht
        have := Nat.pow_le_pow_right (by decide : 0 < 3) ht
        omega
      by_cases ht0 : t = 0
      · exact Or.inr (Or.inl ht0)
      left
      have ht1 : t = 1 := by omega
      rw [ht1,pow_one] at ht
      have hs3 : s ≠ 3 := by
        intro he
        rw [he] at ht
        have := Nat.le_of_dvd (show 0 < 3+1 by decide) ht
        have hp3 : p = 3 := by omega
        exact (by decide : ¬3 ∣ 3+1) (hp3 ▸ ht)
      obtain ⟨i,hi⟩ := ho
      omega
    · have hh' : s+1 < 3^(s-4) := by
        have hs' : 7 ≤ s := by omega
        clear * - hs'
        induction s, hs' using Nat.le_induction with
        | base => decide
        | succ n hn ih =>
          rw [show n+1-4 = (n-4)+1 by omega,pow_succ]
          omega
      right;right
      by_contra! hn
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (show s-4 ≤ t by omega)
      omega
  unfold liftSize gainThree gainFive
  split_ifs <;> omega

theorem liftLambda_lt (hp : p.Prime) (h2 : p ≠ 2) (hg : 0 < g)
    (hs : 3 ≤ s) (ho : Odd s) : liftLambda p (s+1) (2*g) < s :=
  liftSize_lt (by have := hp.two_le;omega)
    (fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)) hs ho (by omega) pow_padicValNat_dvd

theorem row_lift (hp : p.Prime) (h2 : p ≠ 2) (hg : 0 < g) (hs : 3 ≤ s) (ho : Odd s)
    (hd : p-1 ∣ 2*(s+1)) (hw : w ≤ s) :
    Row s (p^g) p w 1 ↔ w ≤ liftLambda p (s+1) (2*g) := by
  have he := gap_even_odd hp h2 (show 0 < s+1 by omega) hd
  have ht := gap_two_odd hp h2
  have hf := gap_four_odd hp h2
  by_cases hn : eta p (2*(s+1)) = 2*g + eta p 4
  · by_cases h3 : p = 3
    · subst p
      rw [he,hf,if_pos (by decide)] at hn
      have ht' : padicValNat 3 (s+1) = 2*g := by omega
      have h := stripP_eq 3 (s+1)
      rw [ht'] at h
      rw [row_three_tie hg hs hw h,liftLambda,liftSize,if_pos rfl,if_pos ht',ht',min_self,
        add_comm (2*g) 2]
    by_cases h5 : p = 5
    · subst p
      rw [he,hf,if_pos (by decide)] at hn
      have ht' : padicValNat 5 (s+1) = 2*g := by omega
      have h := stripP_eq 5 (s+1)
      obtain ⟨v,hv⟩ := stripP_even ho
      rw [ht',hv] at h
      rw [row_five_tie hg hs hw h,liftLambda,liftSize,if_neg h3,if_pos rfl,if_pos ht',ht',hv,
        min_self,add_comm (2*g) 1]
    have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    have h6 : p ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hp)
    have := hp.two_le
    rw [row_large_tie hp (by omega) hg hs hw hn,leading,ht,he,hf,if_neg h3,if_neg (by omega),
      liftLambda,liftSize,if_neg h3,if_neg h5,zero_add,add_zero]
  rw [row_unequal hp h2 hg hs hw hn,leading,ht,he,hf,liftLambda,liftSize]
  rw [he,hf] at hn
  split_ifs at hn ⊢ <;> omega

end Detector
