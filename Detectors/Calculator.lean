import Detectors.Assembly

/-!
# An executable end-to-end calculation

Generator search terminates by the existence proof. The cost grows rapidly
with the inputs. These definitions prioritize a short verified path.
-/
namespace Detector

variable {p z A k : ℕ}

def candidate (p z : ℕ) : Bool :=
  decide (1 < z ∧ z.Coprime p ∧ z^(p-1) % p = 1%p ∧
    (∀ i ∈ Finset.Ico 1 (p-1), z^i % p ≠ 1%p) ∧ z^(p-1) % (p^2) ≠ 1%(p^2))

theorem candidate_iff (hp : p.Prime) (h2 : p ≠ 2) :
    candidate p z = true ↔ Generator p z := by
  unfold candidate
  rw [decide_eq_true_eq]
  have ht : 0 < p-1 := tsub_pos_of_lt hp.one_lt
  constructor
  · rintro ⟨hz,hc,he,hm,hl⟩
    have hg := Nat.one_lt_pow ht.ne' hz
    refine ⟨hz,hc,fun h => (h2 h).elim,fun _ t => ?_,fun _ =>
      ⟨by decide,fun h => (h2 h).elim,hg,?_⟩⟩
    · have h (i : ℕ) : z^i % p = 1%p ↔ (z:ZMod p)^i = 1 := by
        rw [← Nat.cast_pow,← Nat.cast_one (R := ZMod p),ZMod.natCast_eq_natCast_iff]
        rfl
      have ho : orderOf (z:ZMod p) = p-1 := (orderOf_eq_iff ht).mpr
        ⟨(h _).mp he,fun i hi hpos => mt (h _).mpr (hm i (Finset.mem_Ico.mpr ⟨hpos,hi⟩))⟩
      rw [← ho,orderOf_dvd_iff_pow_eq_one]
      exact h _
    · rw [order_eq hp (tsub_pos_of_lt hg),pow_one,← Nat.modEq_iff_dvd' hg.le,
        ← Nat.modEq_iff_dvd' hg.le]
      exact ⟨(show z^(p-1) ≡ 1 [MOD p] from he).symm,fun he => hl he.symm⟩
  · intro hz
    refine ⟨hz.gt,hz.cop,(hz.period h2 _).mpr (dvd_refl _),?_,?_⟩
    · intro i hi he
      obtain ⟨h1,h2'⟩ := Finset.mem_Ico.mp hi
      exact (not_le_of_gt h2') (Nat.le_of_dvd h1 ((hz.period h2 _).mp he))
    · intro he
      have h := (principal_cong_iff (t:=1) (w:=2) (hz.lift h2) hp).mp
        (by rw [pow_one];exact he)
      exact hp.not_dvd_one (by simpa using h)

theorem exists_candidate (hp : p.Prime) (h2 : p ≠ 2) : ∃ z, candidate p z = true := by
  obtain ⟨z,hz⟩ := generator_exists hp
  exact ⟨z,(candidate_iff hp h2).mpr hz⟩

def generator (p : ℕ) :=
  if hp : p.Prime then
    if h : p = 2 then 5 else Nat.find (exists_candidate hp h)
  else 0

theorem generator_spec (hp : p.Prime) : Generator p (generator p) := by
  rw [generator,dif_pos hp]
  split
  · rename_i h2
    subst p
    obtain ⟨z,hz⟩ := generator_exists hp
    rwa [← hz.two rfl]
  · rename_i h2
    exact (candidate_iff hp h2).mp (Nat.find_spec (exists_candidate hp h2))

def exactG (k A : ℕ) (B : ℤ) :=
  let q := decompose A B
  assemble q.a (gamma (k-5) q.U q.L) (localExp q.U q.a q.L q.C generator (k-5))

def exactJoint (A : ℕ) (B : ℤ) :=
  let q := decompose A B
  assemble q.a (gammaStar q.U) (localStar q.U q.a q.L q.C generator)

/-- Exact value for every allowed weight and every cutoff. -/
theorem exactG_spec (ha : 0 < A) (hk : Even k) (h6 : 6 ≤ k) (B : ℤ) (X : ℕ) :
    exactG k A B = G k A B X :=
  (g_formula (decompose_spec ha B) (Z:=generator) (fun _ hp _ => generator_spec hp)
    (weight_odd hk h6) X).symm

/-- Exact value for the simultaneous gcd at every cutoff. -/
theorem exactJoint_spec (ha : 0 < A) (B : ℤ) (X : ℕ) :
    exactJoint A B = joint A B X :=
  (joint_formula (decompose_spec ha B) (Z:=generator) (fun _ hp _ => generator_spec hp) X).symm

end Detector
