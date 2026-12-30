import Detectors.Reduction
import Detectors.Probes

/-!
# Exact local divisibility on every progression

The equivalence here is at arbitrary prime-power precision. It is separate
from any shortening of the lists of witnesses.
-/
namespace Detector

variable {A U a L C m n p d R j w Q s X e f v : ℕ} {B : ℤ}

/-- Lemma 1, including the j lower bound at primes outside the reduced step. -/
theorem local_test (H : Reduced A B U a L C) (hp : p.Prime) (hl : Part p L d R) :
    Vanish s A B X (p^w) ↔
      ∀ j, Admissible p a d j → Tests s (U*p^j) a (p^j) C (p^w) := by
  constructor
  · intro h j hj
    apply tests_necessary (mul_pos H.up (pow_pos hp.pos _)) H.ap (pow_pos hp.pos _)
    exact fun _ ht _ he => H.free_input hp hl hj.1 h ht he
  · intro h n hn
    obtain ⟨j,t,hj,rfl,hc,ht,he⟩ := H.part_index hp hl hn w
    exact (h j hj).apply hc ht he

def cost (p s : ℕ) := padicValNat p (den s)

theorem b_pp (hp : p.Prime) (hs : Odd s) (n e : ℕ) :
    p^e ∣ b s n ↔ p^(cost p s + e) ∣ num s n := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← den_mul_b hs]
  by_cases hb : b s n = 0
  · simp [hb]
  rw [padicValNat_dvd_iff_le hb,
    padicValNat_dvd_iff_le (mul_ne_zero (den_pos s).ne' hb),
    padicValNat.mul (den_pos s).ne' hb, cost, Nat.add_le_add_iff_left]

theorem g_pp (hA : 0 < A) (hp : p.Prime) (hs : Odd s) :
    p^e ∣ g s A B X ↔ Vanish s A B X (p^(cost p s + e)) := by
  rw [dvd_g_iff hA hs, Vanish]
  exact forall_congr' fun n => imp_congr_right fun _ => b_pp hp hs n e

/-- Exactly the valuations E_k in the paper, with the weight supplied. -/
noncomputable def E (p k A : ℕ) (B : ℤ) (X : ℕ := 1) := padicValNat p (G k A B X)

noncomputable def Estar (p A : ℕ) (B : ℤ) (X : ℕ := 1) := padicValNat p (joint A B X)

/-- A prime-power characterization of the individual coefficient gcd. -/
theorem g_local (H : Reduced A B U a L C) (hp : p.Prime) (hl : Part p L d R)
    (hs : Odd s) :
    p^e ∣ g s A B X ↔ ∀ j, Admissible p a d j →
      Tests s (U*p^j) a (p^j) C (p^(cost p s + e)) :=
  (g_pp H.pos hp hs).trans (local_test H hp hl)

theorem E_local {k : ℕ} (H : Reduced A B U a L C) (hp : p.Prime) (hl : Part p L d R)
    (hk : Even k) (h6 : 6 ≤ k) :
    e ≤ E p k A B X ↔ ∀ j, Admissible p a d j →
      Tests (k-5) (U*p^j) a (p^j) C (p^(cost p (k-5) + e)) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [E,G,← padicValNat_dvd_iff_le (g_pos H.pos (weight_odd hk h6) B X).ne']
  exact g_local H hp hl (weight_odd hk h6)

theorem joint_local (H : Reduced A B U a L C) (hp : p.Prime) (hl : Part p L d R) :
    p^e ∣ joint A B X ↔ ∀ s, Odd s → ∀ j, Admissible p a d j →
      Tests s (U*p^j) a (p^j) C (p^(cost p s + e)) := by
  rw [dvd_joint_iff H.pos]
  exact forall_congr' fun _ => imp_congr_right fun hs => g_local H hp hl hs

theorem single_local (H : Reduced A B U a L C) (hp : p.Prime) (ha : p ∣ a)
    (hs : Odd s) :
    p^e ∣ g s A B X ↔ Tests s U a 1 C (p^(cost p s + e)) := by
  have hl : Part p L 0 L := ⟨by simp, Nat.Coprime.of_dvd_right ha H.la⟩
  rw [g_local H hp hl hs]
  constructor
  · intro h
    simpa using h 0 ⟨le_rfl, fun _ => rfl⟩
  · intro h j hj
    simpa [hj.2 ha] using h

theorem pure_reduction (hp : p.Prime) (hf : 0 < f) (hc : C.Coprime p) (v : ℕ) :
    Reduced (p^(v+f)) ((p^v*C : ℕ) : ℤ) (p^v) (p^f) 1 C := by
  refine ⟨pow_pos hp.pos _, pow_pos hp.pos _, zero_lt_one, by rw [pow_add, mul_one],
    Int.ModEq.refl _, ?_,hc.pow_right _,one_dvd _⟩
  exact fun _ hr hd => dvd_pow (hr.dvd_of_dvd_pow hd) hf.ne'

/-- Pure prime-power step. The square condition is retained even at p=2. -/
def PureTests (s v p f C Q : ℕ) : Prop :=
  (∀ x y : ℕ, x.Coprime p → y.Coprime p → x*y ≡ C [MOD p^f] →
    P s (p^v) (x : ZMod Q) y = 0) ∧
  (∀ z : ℕ, z.Coprime p → z*z ≡ C [MOD p^f] →
    F s (p^v) (z : ZMod Q) = 0)

theorem pure_g (hp : p.Prime) (hf : 0 < f) (hc : C.Coprime p) (hs : Odd s) :
    p^e ∣ g s (p^(v+f)) ((p^v*C : ℕ) : ℤ) X ↔
      PureTests s v p f C (p^(cost p s + e)) := by
  rw [single_local (pure_reduction hp hf hc v) hp (dvd_pow (dvd_refl _) hf.ne') hs]
  simp only [Tests, PureTests, one_mul, ← pow_add,
    Nat.coprime_pow_right_iff (show 0 < f + (cost p s + e) by omega)]

end Detector
