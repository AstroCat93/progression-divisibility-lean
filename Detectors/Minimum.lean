import Detectors.FiniteLocal

/-!
# Finite exponents with zero entries handled correctly

Taking a gcd before computing its order treats a zero entry as having
infinite order. For valid inputs the entire gcd is strictly positive.
-/
namespace Detector
open Finset
variable {A a C U L p z f d w s X e n m : ℕ} {B : ℤ} {V : List Slot}

/-- The gcd of the signed entries of one list, using absolute values. -/
def raw (V : List Slot) (s : ℕ) := V.toFinset.gcd fun S => S.value s

def higher (V : List Slot) :=
  V.toFinset.gcd fun S => (range S.width).gcd fun i => S.value (2*i+3)

def localG (V : List Slot) (p s : ℕ) := raw V s / p^(cost p s)
def localJoint (V : List Slot) (p : ℕ) :=
  (localG V p 1).gcd (higher V / p^(cost p 3))

theorem raw_iff : n ∣ raw V s ↔ Pass V s n := by
  simp only [raw,Finset.dvd_gcd_iff,List.mem_toFinset,Slot.dvd_value,Pass]

theorem higher_iff : n ∣ higher V ↔
    ∀ S ∈ V, ∀ i < S.width, S.eval (2*i+3) (ZMod n) = 0 := by
  simp only [higher,Finset.dvd_gcd_iff,List.mem_toFinset,Finset.mem_range,Slot.dvd_value]

theorem localG_iff (h0 : Pass V s (p^(cost p s))) :
    p^e ∣ localG V p s ↔ Pass V s (p^(cost p s+e)) := by
  rw [localG,Nat.dvd_div_iff_mul_dvd (raw_iff.mpr h0),←pow_add,raw_iff]

theorem localJoint_iff (h0 : JointPass V p 0) :
    p^e ∣ localJoint V p ↔ JointPass V p e := by
  unfold JointPass at h0
  simp only [add_zero] at h0
  rw [localJoint,Nat.dvd_gcd_iff,localG_iff h0.1,
    Nat.dvd_div_iff_mul_dvd ((higher_iff (n:=p^(cost p 3))).mpr h0.2),← pow_add,higher_iff]
  rfl

theorem same_prime_order (hp : p.Prime) (hn : 0 < n)
    (h : ∀ e : ℕ, p^e ∣ n ↔ p^e ∣ m) :
    0 < m ∧ padicValNat p n = padicValNat p m := by
  have hm : 0 < m := by
    by_contra! hz
    exact (order_eq hp hn).mp (rfl : padicValNat p n = _) |>.2
      ((h _).mpr (by rw [Nat.eq_zero_of_le_zero hz];exact dvd_zero _))
  refine ⟨hm,?_⟩
  rw [order_eq hp hn,h,h,← order_eq hp hm]

def makeSlots (U a L C p z : ℕ) :=
  slots U a C p z (padicValNat p a) (padicValNat p L)

theorem makeSlots_length : (makeSlots U a L C p z).length ≤ 88 := slots_length

theorem g_list_iff (H : Reduced A B U a L C) (hp : p.Prime)
    (hz : Generator p z) (hs : Odd s) :
    p^e ∣ g s A B X ↔ p^e ∣ localG (makeSlots U a L C p z) p s := by
  obtain ⟨f,r,hl⟩ := exists_part hp H.ap
  obtain ⟨d,r',hd⟩ := exists_part hp H.lp
  rw [makeSlots,hl.order hp H.ap,hd.order hp H.lp]
  have h0 := (g_slots (e:=0) (X:=X) H hp hl hd hz hs).mp
    (by rw [pow_zero];exact one_dvd _)
  rw [add_zero] at h0
  exact (g_slots H hp hl hd hz hs).trans (localG_iff h0).symm

theorem joint_list_iff (H : Reduced A B U a L C) (hp : p.Prime) (hz : Generator p z) :
    p^e ∣ joint A B X ↔ p^e ∣ localJoint (makeSlots U a L C p z) p := by
  obtain ⟨f,r,hl⟩ := exists_part hp H.ap
  obtain ⟨d,r',hd⟩ := exists_part hp H.lp
  rw [makeSlots,hl.order hp H.ap,hd.order hp H.lp]
  have h0 := (joint_slots (e:=0) (X:=X) H hp hl hd hz).mp
    (by rw [pow_zero];exact one_dvd _)
  exact (joint_slots H hp hl hd hz).trans (localJoint_iff h0).symm

theorem list_order (H : Reduced A B U a L C) (hp : p.Prime)
    (hz : Generator p z) (hs : Odd s) (X : ℕ) :
    0 < localG (makeSlots U a L C p z) p s ∧
    padicValNat p (g s A B X) = padicValNat p (localG (makeSlots U a L C p z) p s) :=
  same_prime_order hp (g_pos H.pos hs B X) (fun _ => g_list_iff H hp hz hs)

theorem list_joint_order (H : Reduced A B U a L C) (hp : p.Prime)
    (hz : Generator p z) (X : ℕ) :
    0 < localJoint (makeSlots U a L C p z) p ∧
    Estar p A B X = padicValNat p (localJoint (makeSlots U a L C p z) p) :=
  same_prime_order hp (joint_pos H.pos B X) (fun _ => joint_list_iff H hp hz)

theorem raw_order (H : Reduced A B U a L C) (hp : p.Prime)
    (hz : Generator p z) (hs : Odd s) (X : ℕ) :
    0 < raw (makeSlots U a L C p z) s ∧
    padicValNat p (raw (makeSlots U a L C p z) s) =
      cost p s + padicValNat p (g s A B X) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨h,h'⟩ := list_order H hp hz hs X
  obtain ⟨f,r,hl⟩ := exists_part hp H.ap
  obtain ⟨d,r',hd⟩ := exists_part hp H.lp
  have h1 : p^(cost p s) ∣ raw (makeSlots U a L C p z) s := by
    rw [raw_iff,makeSlots,hl.order hp H.ap,hd.order hp H.lp]
    exact (g_slots (e:=0) (X:=X) H hp hl hd hz hs).mp (by rw [pow_zero];exact one_dvd _)
  have he : raw (makeSlots U a L C p z) s =
      p^(cost p s) * localG (makeSlots U a L C p z) p s := (Nat.mul_div_cancel' h1).symm
  rw [he,padicValNat.mul (pow_pos hp.pos _).ne' h.ne',padicValNat.prime_pow,h']
  exact ⟨mul_pos (pow_pos hp.pos _) h,rfl⟩

end Detector
