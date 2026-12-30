import Detectors.HalfPeriod

/-!
# The initial values and the first separating weight

The explicit uniform bound avoids a separate derivative argument. Exactly
one exponent gap reaches the field period at the separating weight.
-/
namespace Detector
open Finset
variable {p q k j v n h e s A a C X : ℕ} {B : ℤ} {S : Finset ℕ} {Q : ℕ → ℕ}

theorem cap_short (hp : 5 ≤ p) (hs : Odd s) (h : 2*s+4 < p-1) : cap p s = 0 := by
  have hh : ∑ t ∈ gaps s, eta p t = 0 := by
    apply sum_eq_zero
    intro i hi
    have hb := gap_bounds hs hi
    have hn : ¬p-1 ∣ i := fun hd => by have := Nat.le_of_dvd hb.1 hd;omega
    rw [eta,if_neg (by omega),if_neg hn]
  rw [cap,hh,Nat.zero_sub]

theorem cap_boundary (hp : p.Prime) (hl : 5 ≤ p) (hs : Odd s) (h : 2*s+4 = p-1) :
    cap p s = 1 := by
  have hh : ∑ t ∈ gaps s, eta p t = 1 := by
    rw [sum_eq_single_of_mem (p-1) (by rw [← h];simp [gaps])]
    · rw [eta,if_neg (by omega),if_pos (dvd_refl _),
        padicValNat.eq_zero_of_not_dvd (subone_coprime hp),add_zero]
    · intro i hi hn
      have hb := gap_bounds hs hi
      have hd : ¬p-1 ∣ i := fun hd => by have := Nat.le_of_dvd hb.1 hd;omega
      rw [eta,if_neg (by omega),if_neg hd]
  rw [cap,hh,cost_large hp hl,Nat.sub_zero]

theorem Separators.early_exact (G : Separators S Q) (H : Panel k S) (hp : p ∈ S)
    (R : Reduced A B (commonCore Q S) a 1 C) (ha : p ∣ a)
    (hs : Odd s) (hjs : s+2 < halfOrder p) (X : ℕ) :
    padicValNat p (g s A B X) = beta p (Q p) := by
  have E := H.good p hp
  have h5 : 5 ≤ p := by have := (E.bound H.six).2.1;omega
  have hb : 2*s+4 < p-1 := by have := E.half.1;omega
  have h1 := hs.add_even even_two
  apply le_antisymm
  · simpa only [cap_short h5 hs hb,add_zero,G.early H hp h1 hjs] using
      uniform_bound R E.prime hs X
  have hh (i : ℕ) (hi : Odd i) (h : i < halfOrder p) :
      p^beta p (Q p) ∣ sigma i (commonCore Q S) := by
    rw [← G.early H hp hi h]
    exact pow_padicValNat_dvd
  rw [order_ge E.prime (g_pos R.pos hs B X),single_local R E.prime ha hs,
    cost_large E.prime h5,zero_add]
  apply Coordinates.tests
  apply (coordinates_iff hs).mpr
  refine dvd_gamma.mpr ⟨hh _ hs (by omega),hh _ h1 hjs,fun hn => dvd_mul_of_dvd_right
    (hh _ ?_ (by omega)) _⟩
  obtain ⟨i,hi⟩ := hs
  exact ⟨i-1,by omega⟩

def separating (p : ℕ) := halfOrder p - 2

theorem Eligible.separates (E : Eligible k p) (hk : 6 ≤ k) :
    Odd (separating p) ∧ 3 ≤ separating p ∧ separating p+2 = halfOrder p := by
  have hb := (E.bound hk).1
  obtain ⟨i,hi⟩ := E.half.2
  unfold separating
  exact ⟨⟨i-1,by omega⟩,by omega,by omega⟩

theorem Separators.upper (G : Separators S Q) (H : Panel k S) (hp : p ∈ S)
    (R : Reduced A B (commonCore Q S) a 1 C) (X : ℕ) :
    Estar p A B X ≤ 1 := by
  have E := H.good p hp
  obtain ⟨hs,_,he⟩ := E.separates H.six
  have h5 : 5 ≤ p := by have := (E.bound H.six).2.1;omega
  have hb : 2*separating p + 4 = p-1 := by have := E.half.1;omega
  have hh := uniform_bound R E.prime hs X
  rw [cap_boundary E.prime h5 hs hb,he,G.half H hp,zero_add] at hh
  exact le_trans ((order_ge E.prime (g_pos R.pos hs B X)).mpr
    ((pow_padicValNat_dvd (p:=p)).trans (joint_dvd_g R.pos hs))) hh

end Detector
