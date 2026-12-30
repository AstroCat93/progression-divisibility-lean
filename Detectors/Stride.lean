import Detectors.Geometric

/-!
# Four consecutive indices suffice for each fixed pair

A second-order recurrence for each prime-power moment is promoted to a
common monic fourth-order recurrence. The argument also covers stride two.
-/
namespace Detector
open Finset
variable {R : Type*} [CommRing R] {p U u v j l s : ℕ}

def diff (a : R) (f : ℕ → R) (i : ℕ) : R := f (i+1) - a * f i

theorem diff_swap (a b : R) (f : ℕ → R) :
    diff a (diff b f) = diff b (diff a f) := by
  funext i
  unfold diff
  ring

def Four (a b c d : R) (f : ℕ → R) : Prop :=
  ∀ i, diff a (diff b (diff c (diff d f))) i = 0

variable {a b c d : R} {f g : ℕ → R}

theorem Four.add (hf : Four a b c d f) (hg : Four a b c d g) :
    Four a b c d (fun i => f i + g i) := by
  intro i
  have hf' := hf i
  have hg' := hg i
  unfold diff at *
  linear_combination hf' + hg'

theorem Four.sub (hf : Four a b c d f) (hg : Four a b c d g) :
    Four a b c d (fun i => f i - g i) := by
  intro i
  have hf' := hf i
  have hg' := hg i
  unfold diff at *
  linear_combination hf' - hg'

theorem Four.mul (hf : Four a b c d f) (z : R) :
    Four a b c d (fun i => f i * z) := by
  intro i
  have h := hf i
  unfold diff at *
  linear_combination z * h

theorem Four.extend (hf : Four a b c d f) (h : ∀ i < 4, f i = 0) :
    ∀ i, f i = 0 := by
  suffices ∀ i, f i = 0 ∧ f (i+1) = 0 ∧ f (i+2) = 0 ∧ f (i+3) = 0 from
    fun i => (this i).1
  intro i
  induction i with
  | zero => exact ⟨h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide)⟩
  | succ i ih =>
    obtain ⟨h0,h1,h2,h3⟩ := ih
    refine ⟨h1,h2,h3,?_⟩
    have he := hf i
    simpa only [diff,h0,h1,h2,h3,mul_zero,sub_zero] using he

theorem Four.bc (h : ∀ i, diff b (diff c f) i = 0) : Four a d b c f := by
  intro i
  have hz : diff b (diff c f) = fun _ => 0 := funext h
  rw [hz]
  simp [diff]

theorem four_mixed (h : (∀ i, diff a (diff c f) i = 0) ∨
      (∀ i, diff a (diff d f) i = 0) ∨ (∀ i, diff b (diff c f) i = 0) ∨
      (∀ i, diff b (diff d f) i = 0)) : Four a b c d f := by
  unfold Four
  rcases h with h|h|h|h
  · rw [diff_swap c d,diff_swap a b,diff_swap a d]
    exact Four.bc h
  · rw [diff_swap a b,diff_swap a c]
    exact Four.bc h
  · rw [diff_swap c d,diff_swap b d]
    exact Four.bc h
  · rw [diff_swap b c]
    exact Four.bc h

theorem moment_next (hp : p.Prime) (j u v : ℕ) :
    moment u v (p^(j+1)) = p^v * moment u v (p^j) + (p^u)^(j+1) := by
  rw [moment_pp _ _ hp,moment_pp _ _ hp,sum_range_succ,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [show j+1-i = j-i+1 by omega,pow_succ,mul_pow]
    ring
  · simp only [Nat.sub_self,pow_zero,one_pow,mul_one]
    rw [← pow_mul,← pow_mul,mul_comm]

theorem moment_stride (hp : p.Prime) (hu : U.Coprime p) (j u v l : ℕ) (hl : l = 1 ∨ l = 2) :
    ∀ i : ℕ, diff ((p:R)^(v*l)) (diff ((p:R)^(u*l))
      (fun i => (moment u v (U*p^(j+l*i)):R))) i = 0 := by
  have rec (m : ℕ) : (moment u v (p^(m+1)):R) =
      (p:R)^v * (moment u v (p^m):R) + ((p:R)^u)^(m+1) := by
    rw [moment_next hp];push_cast;rfl
  intro i
  simp only [diff,moment_mul _ _ (hu.pow_right _),Nat.cast_mul]
  rcases hl with rfl|rfl
  · simp only [one_mul,mul_one]
    rw [← add_assoc,← add_assoc,rec,rec]
    ring
  · rw [show j+2*(i+1+1) = j+2*i+1+1+1+1 by omega,
      show j+2*(i+1) = j+2*i+1+1 by omega,rec,rec,rec,rec]
    ring

theorem four_W (hp : p.Prime) (hu : U.Coprime p) (j l s : ℕ) (hl : l = 1 ∨ l = 2)
    (x y : R) : Four ((p:R)^(0*l)) ((p:R)^(2*l)) ((p:R)^(s*l)) ((p:R)^((s+2)*l))
      (fun i => W s (U*p^(j+l*i)) x y) := by
  let D := Four ((p:R)^(0*l)) ((p:R)^(2*l)) ((p:R)^(s*l)) ((p:R)^((s+2)*l))
  have h1 : D (fun i => (moment s 0 (U*p^(j+l*i)):R)) :=
    four_mixed (.inl (moment_stride hp hu j s 0 l hl))
  have h2 : D (fun i => (moment s 2 (U*p^(j+l*i)):R)) :=
    four_mixed (.inr (.inr (.inl (moment_stride hp hu j s 2 l hl))))
  have h3 : D (fun i => (moment (s+2) 0 (U*p^(j+l*i)):R)) :=
    four_mixed (.inr (.inl (moment_stride hp hu j (s+2) 0 l hl)))
  have h4 : D (fun i => (moment (s+2) 2 (U*p^(j+l*i)):R)) :=
    four_mixed (.inr (.inr (.inr (moment_stride hp hu j (s+2) 2 l hl))))
  unfold D at *
  exact (((h1.mul (x^s)).sub ((h2.mul (x^s)).mul (y^2))).sub
    (h3.mul (x^(s+2)))).add ((h4.mul (x^(s+2))).mul (y^2))

theorem P_indices (hp : p.Prime) (hu : U.Coprime p) (x y : R)
    (h : ∀ i < 4, P s (U*p^(j+i)) x y = 0) : ∀ i, P s (U*p^(j+i)) x y = 0 := by
  have H := (four_W hp hu j 1 s (.inl rfl) x y).add (four_W hp hu j 1 s (.inl rfl) y x)
  simp only [one_mul] at H
  exact H.extend h

theorem F_indices (hp : p.Prime) (hu : U.Coprime p) (z : R)
    (h : ∀ i < 4, F s (U*p^(j+2*i)) z = 0) : ∀ i, F s (U*p^(j+2*i)) z = 0 :=
  (four_W hp hu j 2 s (.inr rfl) z z).extend h

end Detector
