import Detectors.Resonance
import Detectors.PureTwo

/-!
# Theorem 3(i). Unit classes at every prime

The sign in the last test is Euler's criterion. See unit_large_square_criterion.
-/
namespace Detector
variable {p s t f C X : ℕ} {B : ℤ}

def unitOrder (p s f C : ℕ) :=
  if p = 2 then twoClass C f - cost 2 s
  else if p = 3 then threeClass s f C
  else if p = 5 then fiveTotal s C
  else if p = 7 ∧ ¬3 ∣ s then rowSeven C
  else if p-1 ∣ 2*s ∧ (C:ZMod p)^(p/2) ≠ 1 then 1 + padicValNat p s else 0

theorem unit_formula (hp : p.Prime) (hf : 0 < f) (hc : C.Coprime p)
    (hb : (C:ℤ) ≡ B [ZMOD ((p^f:ℕ):ℤ)]) (hs : Odd s) (X : ℕ) :
    padicValNat p (g s (p^f) B X) = unitOrder p s f C := by
  unfold unitOrder
  split
  · subst p;exact unit_two hf hc hb hs X
  split
  · subst p;exact unit_three hf hc hb hs X
  split
  · subst p;exact unit_five hf hc hb hs X
  split
  · rename_i h
    obtain ⟨rfl,hn⟩ := h
    exact unit_seven hf hc hb hs hn X
  have hl : 11 ≤ p ∨ p = 7 ∧ 3 ∣ s := by
    by_contra! h
    have h4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
    have h6 : p ≠ 6 := fun he => (by decide : ¬ Nat.Prime 6) (he ▸ hp)
    have h8 : p ≠ 8 := fun he => (by decide : ¬ Nat.Prime 8) (he ▸ hp)
    have h9 : p ≠ 9 := fun he => (by decide : ¬ Nat.Prime 9) (he ▸ hp)
    have h10 : p ≠ 10 := fun he => (by decide : ¬ Nat.Prime 10) (he ▸ hp)
    have := hp.two_le
    omega
  exact unit_large hp hl hf hc hb hs X

theorem eleven_two (X : ℕ) : E 11 10 11 2 X = 1 := by
  have hh := unit_large (by decide : Nat.Prime 11) (.inl le_rfl) (by decide : 0 < 1)
    (by decide : Nat.Coprime 2 11) (B := 2) (by decide) (by decide : Odd 5) X
  rw [if_pos (by decide),padicValNat.eq_zero_of_not_dvd (by decide : ¬11 ∣ 5),add_zero,
    pow_one] at hh
  exact hh

end Detector
