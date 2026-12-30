import Detectors.ThreeOrders
import Detectors.Counter208

/-!
# Composite steps in the supplement

These are finite residue certificates of lower bounds on entire infinite
classes. All concrete arithmetic is checked by the kernel.
-/
namespace Detector
variable {A U a C s w X : ℕ} {B : ℤ} {R : Type*} [CommRing R]

theorem no_square_mod {m : ℕ} (hd : m ∣ a)
    (h : ∀ z : ZMod m, z*z ≠ (C : ZMod m)) (z : ℕ) (he : 1*(z*z) ≡ C [MOD a]) : False := by
  rw [one_mul] at he
  have he' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (he.of_dvd hd)
  rw [Nat.cast_mul] at he'
  exact h _ he'

theorem small96 (X : ℕ) : Estar 2 96 4 X = 0 ∧ Estar 2 96 68 X = 1 := by
  have h4 : padicValNat 2 (g 1 96 4 X) = 0 :=
    order_of_witness Nat.prime_two (by decide) odd_one (one_dvd _)
      (n := 4) (by unfold Tail; decide) (by decide)
  have H : Reduced 96 68 (2^2) 24 1 17 :=
    ⟨by decide,by decide,by decide,rfl,by decide,
      fixed_of_power Nat.prime_two (by decide) 2,by decide,by decide⟩
  have h1 : 2^1 ∣ g 1 96 68 X := by
    rw [single_local H Nat.prime_two (by decide) odd_one,cost_two_first]
    constructor
    · intro x y hx hy _
      have h : ∀ u v : ZMod 4, u^2 = 1 → v^2 = 1 → P 1 4 u v = 0 := by decide
      have hu (z : ℕ) (hz : z.Coprime (24*2^(1+1))) : (z:ZMod 4)^2 = 1 := by
        have he := pow_unit (split_coprime (by decide : 0 < 1+1) hz).2 2
        rwa [show (2^2:ℕ).totient = 2 by decide] at he
      exact h _ _ (hu x hx) (hu y hy)
    · intro z _ he
      exact (no_square_mod (by decide : 3 ∣ 24) (by decide) z he).elim
  have h5 : 2^1 ∣ g 5 96 68 X := by
    rw [single_local H Nat.prime_two (by decide) (by decide),cost_two (by decide)]
    constructor
    · intro x y hx hy he
      rw [one_mul] at he
      have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (he.of_dvd (by decide : 8 ∣ 24))
      have H8 : (↑(x*y):ZMod 8) = 1 := h.trans (by decide)
      obtain ⟨v,hv⟩ := mod8_decomp (t := x*y) 1 (by simpa using H8) (by decide)
      rw [pair16 (by decide : 0 < 2) (by decide : 3 ≤ 5)
        (split_coprime (by decide : 0 < 3+1) hx).2 (split_coprime (by decide : 0 < 3+1) hy).2,
        ← Nat.cast_mul,hv]
      push_cast
      have h0 : (16:ZMod 16) = 0 := by decide
      linear_combination -(v+4*(v:ZMod 16)^2)*h0
    · intro z _ he
      exact (no_square_mod (by decide : 3 ∣ 24) (by decide) z he).elim
  have h6 : padicValNat 2 (g 1 96 68 X) = 1 :=
    order_of_witness Nat.prime_two H.pos odd_one h1 (n := 68) (by unfold Tail; decide) (by decide)
  exact ⟨joint_of_weight Nat.prime_two (by decide) odd_one (one_dvd _) h4,
    joint_of_weight Nat.prime_two H.pos odd_one
      ((two_dvd H Nat.prime_two (u := 5) (by decide) (by decide)
        (fun _ _ => .inl rfl)).mpr ⟨h1,h5⟩) h6⟩

def Ksq (s h : ℕ) (X T : R) : R :=
  ((moment s 0 h : R) + moment (s+2) 2 h*T^2) * (X^(s+1)+X*T^s) -
  moment s 2 h * (X^s*T^2+X^2*T^s) -
  moment (s+2) 0 h * (X^(s+2)+T^(s+2))

theorem Ksq_eq (s h : ℕ) (x T : R) : K s h x T = Ksq s h (x^2) T := by
  unfold K Ksq
  ring

theorem scaled_rep {Q m d : ℕ} (hd : 0 < d) (hQ : Q ∣ m*d) (n : ℕ) :
    ∃ i : Fin d, (m:ZMod Q)*n = m*(i.val:ZMod Q) := by
  refine ⟨⟨n%d,Nat.mod_lt n hd⟩,?_⟩
  rw [← Nat.cast_mul, ← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  exact ((Nat.mod_modEq n d).symm.mul_left' m).of_dvd hQ

def table288 (s Q : ℕ) := ∀ i : Fin 32, ∀ j : Fin 16,
  Ksq s 6 (1+8*(i.val:ZMod Q)) (3+16*(j.val:ZMod Q)) = 0

theorem test288 {Q : ℕ} (hd : Q ∣ 256) (h : table288 s Q) : Tests s 6 48 1 19 Q := by
  constructor
  · intro x y hx _ he
    obtain ⟨hxa,hxQ⟩ := Nat.coprime_mul_iff_right.mp hx
    obtain ⟨u,hu⟩ := odd_sq_eight (Nat.coprime_two_right.mp
      (Nat.Coprime.of_dvd_right (by decide : 2 ∣ 48) hxa))
    rw [one_mul] at he
    have ht : (x*y)%16 = 3 := he.of_dvd (by decide : 16 ∣ 48)
    have hv : x*y = 3+16*((x*y)/16) := by
      have hm := Nat.mod_add_div (x*y) 16
      rwa [ht,eq_comm] at hm
    obtain ⟨i,hi⟩ := scaled_rep (by decide : 0 < 32) (m := 8) hd u
    obtain ⟨j,hj⟩ := scaled_rep (by decide : 0 < 16) (m := 16) hd (x*y/16)
    apply pair_of_K hxQ
    rw [Ksq_eq,← Nat.cast_pow,hu,hv,Nat.cast_add,Nat.cast_add,Nat.cast_mul 8,
      Nat.cast_mul 16,hi,hj]
    push_cast
    exact h i j
  · intro z _ he
    exact (no_square_mod (by decide : 4 ∣ 48) (by decide) z he).elim

set_option maxHeartbeats 3000000 in
theorem rows288 : table288 1 256 ∧ table288 3 128 ∧ table288 5 256 := by
  unfold table288
  decide

theorem orders288 (X : ℕ) : E 2 6 288 114 X = 7 ∧ E 2 8 288 114 X = 4 ∧
    E 2 10 288 114 X = 5 := by
  have H : Reduced 288 114 6 48 1 19 :=
    ⟨by decide,by decide,by decide,rfl,by decide,
      fun _ _ hd => hd.trans (by decide : 6 ∣ 48),by decide,by decide⟩
  have hn : Tail 288 114 0 114 := by unfold Tail; decide
  have h (s e : ℕ) (hs : Odd s) (hd : 2^(cost 2 s + e) ∣ 256)
      (hl : table288 s (2^(cost 2 s + e))) (hu : ¬ 2^(e+1) ∣ b s 114) :
      padicValNat 2 (g s 288 114 X) = e := by
    apply order_of_witness Nat.prime_two H.pos hs _ hn hu
    rw [single_local H Nat.prime_two (by decide) hs]
    exact test288 hd hl
  refine ⟨h 1 7 odd_one ?_ ?_ (by decide),h 3 4 (by decide) ?_ ?_ (by decide),
    h 5 5 (by decide) ?_ ?_ (by decide)⟩
  · rw [cost_two_first]; decide
  · rw [cost_two_first]; exact rows288.1
  · rw [cost_two (by decide)]; decide
  · rw [cost_two (by decide)]; exact rows288.2.1
  · rw [cost_two (by decide)]; decide
  · rw [cost_two (by decide)]; exact rows288.2.2

end Detector
