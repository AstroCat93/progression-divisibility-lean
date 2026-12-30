import Detectors.UnitFormula

/-!
# A one-variable test for the nonunit class

The value tested here is the paper's fixed-product bracket multiplied by
the unit x². The finite check for a generator uses only the six frequencies
of K. No value computed by the executable is used in a proof.
-/
namespace Detector
variable {p s g w t z x h i : ℕ}

theorem row_generator (hp : p.Prime) (hz : Generator p z) :
    Row s h p w t ↔ ∀ i < 6, Depth p w (K s h ((z:ℤ)^i) t) := by
  constructor
  · intro H i _
    rw [← Nat.cast_pow,K_depth]
    exact H _ (hz.cop.pow_left i)
  · intro H a ha
    have h0 (i : ℕ) (hi : i < 6) : K s h ((z:ZMod (p^w))^i) t = 0 := by
      rw [← Nat.cast_pow, ← K_depth,Nat.cast_pow]
      exact H i hi
    obtain ⟨i,hi|⟨_,hi⟩⟩ := hz.orbit hp w ha
    · rw [hi];exact K_x h0 i
    · rw [hi,K_neg];exact K_x h0 i

def inside (m : ℕ) (P X : ℤ) : ℤ :=
  (X-P)*(X^m-1) + P*(X^2-1)

def bracket (m : ℕ) (P X : ℤ) : ℤ := (1-X)*inside m P X

theorem depth_bracket (hp : p.Prime) (hg : 0 < g) (hs : 3 ≤ s) (hw : w ≤ s)
    (hx : x.Coprime p) :
    Depth p w (K s (p^g) (x:ℤ) 1) ↔
      Depth p w (bracket (s+1) ((p:ℤ)^(2*g)) ((x:ℤ)^2)) := by
  have hu := ((ZMod.isUnit_iff_coprime x (p^w)).mpr (hx.pow_right _)).pow 2
  rw [show (1:ℤ) = ((1:ℕ):ℤ) by rfl, K_depth, Nat.cast_one,depth_cast,
    K_high hp hg hs hw,← hu.mul_right_inj,mul_zero]
  simp only [bracket,inside,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_one,Int.cast_sub,
    Int.cast_add]
  ring_nf

theorem row_bracket (hp : p.Prime) (hg : 0 < g) (hs : 3 ≤ s) (hw : w ≤ s) :
    Row s (p^g) p w 1 ↔
      ∀ x : ℕ, x.Coprime p → Depth p w (bracket (s+1) ((p:ℤ)^(2*g)) ((x:ℤ)^2)) := by
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [← depth_bracket hp hg hs hw hx]
  simpa only [Nat.cast_one] using (K_depth (s:=s) (p:=p) (w:=w) (h:=p^g) (u:=x) (t:=1)).symm

theorem six_brackets (hp : p.Prime) (hz : Generator p z) (hg : 0 < g) (hs : 3 ≤ s)
    (hw : w ≤ s) :
    Row s (p^g) p w 1 ↔
      ∀ i < 6, Depth p w (bracket (s+1) ((p:ℤ)^(2*g)) (((z:ℤ)^i)^2)) := by
  rw [row_generator hp hz]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [Nat.cast_one,← Nat.cast_pow, depth_bracket hp hg hs hw (hz.cop.pow_left _)]

theorem tight_power (hp : p.Prime) (i : ℕ) : Tight p i ((p:ℤ)^i) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← Nat.cast_pow,tight_nat hp (pow_pos hp.pos _),padicValNat.prime_pow]

theorem tight_cop (hp : p.Prime) (hx : x.Coprime p) : Tight p 0 x := by
  rw [tight_zero,Int.natCast_dvd_natCast]
  exact hp.coprime_iff_not_dvd.mp hx.symm

theorem Generator.gap (hz : Generator p z) (hp : p.Prime) (hi : 0 < i) :
    Tight p (eta p i) ((z:ℤ)^i-1) := by
  have ht := Nat.one_lt_pow hi.ne' hz.gt
  have h := (tight_nat hp (tsub_pos_of_lt ht)).mpr (hz.valuation hp hi)
  rwa [Nat.cast_sub ht.le,Nat.cast_pow,Nat.cast_one] at h

theorem gap_depth (hp : p.Prime) (h2 : p ≠ 2) (hx : x.Coprime p) (hi : 0 < i) :
    Depth p (eta p i) ((x:ℤ)^i-1) := by
  obtain ⟨z,hz⟩ := generator_exists hp
  obtain ⟨j,he|⟨h,_⟩⟩ := hz.orbit hp (eta p i) hx
  · have H := (hz.gap hp hi).lo
    rw [depth_cast,Int.cast_sub,Int.cast_pow,Int.cast_one,Int.cast_natCast,
      sub_eq_zero] at H ⊢
    rw [he,← pow_mul,mul_comm,pow_mul,H,one_pow]
  · exact (h2 h).elim

theorem gap_two_odd (hp : p.Prime) (h2 : p ≠ 2) :
    eta p 2 = if p = 3 then 1 else 0 := by
  have H := hp.two_le
  rw [eta,if_neg h2]
  by_cases h : p = 3
  · subst p
    rw [if_pos (by decide),padicValNat.eq_zero_of_not_dvd (by decide),if_pos rfl]
  · rw [if_neg (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd;omega),
      if_neg h]

theorem gap_four_odd (hp : p.Prime) (h2 : p ≠ 2) :
    eta p 4 = if p = 3 ∨ p = 5 then 1 else 0 := by
  have H := hp.two_le
  have h4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
  rw [eta,if_neg h2]
  by_cases h : p = 3 ∨ p = 5
  · rw [if_pos h]
    rcases h with rfl | rfl <;>
      rw [if_pos (by decide),padicValNat.eq_zero_of_not_dvd (by decide)]
  · rw [if_neg (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 4) hd;omega),
      if_neg h]

theorem gap_even_odd (hp : p.Prime) (h2 : p ≠ 2) (hi : 0 < i)
    (hd : p-1 ∣ 2*i) : eta p (2*i) = 1 + padicValNat p i := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn : ¬p ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  rw [eta,if_neg h2,if_pos hd,padicValNat.mul (by decide) hi.ne',
    padicValNat.eq_zero_of_not_dvd hn,zero_add]

end Detector
