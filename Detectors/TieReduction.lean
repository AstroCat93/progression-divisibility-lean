import Detectors.LinearPower

/-!
# Cancelling the common scale at 3 and 5
-/
namespace Detector
variable {p a k j r w s g u v : ℕ} {x y : ℤ}

abbrev SharpSix (p e : ℕ) (f : ℕ → ℤ) : Prop :=
  (∀ i : Fin 6, Depth p e (f i)) ∧ (∃ i : Fin 6, ¬Depth p (e+1) (f i))

theorem SharpSix.transfer {f h : ℕ → ℤ} (H : SharpSix p j f) (hj : j < k)
    (he : ∀ i, h i ≡ f i [ZMOD (p:ℤ)^k]) : SharpSix p j h := by
  obtain ⟨hl,i,hn⟩ := H
  exact ⟨fun l => (depth_same (he l) hj.le).mpr (hl l),i,mt (depth_same (he i) hj).mp hn⟩

theorem SharpSix.scale {f h : ℕ → ℤ} (hp : p.Prime) (H : SharpSix p j f) (hj : j < k)
    (he : ∀ i, h i ≡ (p:ℤ)^a*f i [ZMOD (p:ℤ)^(a+k)]) :
    SharpSix p (a+j) h := by
  apply SharpSix.transfer (f := fun i => (p:ℤ)^a*f i) _ (Nat.add_lt_add_left hj a) he
  obtain ⟨hl,i,hn⟩ := H
  refine ⟨fun l => depth_add (tight_power hp a).lo (hl l),i,?_⟩
  have hh := Tight.mul hp (tight_power hp a) (show Tight p j (f i) from ⟨hl i,hn⟩)
  exact hh.hi

theorem SharpSix.iff {f : ℕ → ℤ} (H : SharpSix p j f) :
    (∀ i < 6, Depth p w (f i)) ↔ w ≤ j := by
  obtain ⟨hl,i,hn⟩ := H
  exact ⟨fun he => (show Tight p j (f i) from ⟨hl i,hn⟩).iff.mp (he i i.isLt),
    fun hw l h => depth_down (hl ⟨l,h⟩) hw⟩

def triple (i : ℕ) := ((4:ℤ)^i-1)/3
def quint (i : ℕ) := (((4:ℤ)^i)^2-1)/5

def reducedThree (D b : ℤ) (i : ℕ) :=
  -triple i * ((4^i-D)*16*i*b + triple i*(4^i+1))

def reducedFive (D b : ℤ) (i : ℕ) :=
  (1-4^i)*((4^i-D)*18*i*b + quint i)

theorem triple_exact (i : ℕ) : (4:ℤ)^i-1 = 3*triple i := by
  unfold triple
  exact (Int.mul_ediv_cancel' (sub_one_dvd_pow_sub_one (4:ℤ) i)).symm

theorem quint_exact (i : ℕ) : ((4:ℤ)^i)^2-1 = 5*quint i := by
  unfold quint
  rw [← pow_mul,mul_comm i,pow_mul]
  exact (Int.mul_ediv_cancel' (dvd_trans (by decide : (5:ℤ) ∣ 4^2-1)
    (sub_one_dvd_pow_sub_one _ i))).symm

theorem reduce_three (hr : 2 ≤ r) (u i : ℕ) :
    bracket (3^r*u) (3^r) (((2:ℤ)^i)^2) ≡
      3^(r+2)*reducedThree (3^r) u i [ZMOD 3^(r+2+3)] := by
  have hx := lift_four hr (i*u)
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp hx.symm
  have hy : ((4:ℤ)^i)^(3^r*u)-1 = 3^r*3*16*(i:ℤ)*u + 3^r*81*a := by
    rw [← pow_mul, show i*(3^r*u) = 3^r*(i*u) by ring]
    rw [Nat.cast_mul] at ha
    linear_combination ha
  have he := triple_exact i
  rw [← pow_mul,mul_comm i,pow_mul,show (2:ℤ)^2 = 4 by decide,bracket,inside,hy,
    show (1:ℤ)-4^i = -(3*triple i) by linear_combination -he,
    show ((4:ℤ)^i)^2-1 = 3*triple i*(4^i+1) by linear_combination (4^i+1)*he,
    reducedThree,Int.modEq_iff_dvd]
  refine ⟨triple i*(4^i-3^r)*a,?_⟩
  ring

theorem reduce_five (hr : 2 ≤ r) (v i : ℕ) :
    bracket (5^r*(2*v)) (5^r) (((2:ℤ)^i)^2) ≡
      5^(r+1)*reducedFive (5^r) v i [ZMOD 5^(r+1+2)] := by
  have hx := lift_sixteen hr (i*v)
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp hx.symm
  have hy : ((4:ℤ)^i)^(5^r*(2*v))-1 = 5^r*5*18*(i:ℤ)*v + 5^r*125*a := by
    rw [← pow_mul, show i*(5^r*(2*v)) = 2*(5^r*(i*v)) by ring,pow_mul,
      show (4:ℤ)^2 = 16 by decide]
    rw [Nat.cast_mul] at ha
    linear_combination ha
  rw [← pow_mul,mul_comm i,pow_mul,show (2:ℤ)^2 = 4 by decide,bracket,inside,hy,quint_exact,
    reducedFive,Int.modEq_iff_dvd]
  refine ⟨(4^i-1)*(4^i-5^r)*a,?_⟩
  ring

end Detector
