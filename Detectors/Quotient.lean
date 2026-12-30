import Detectors.ClassDepth

/-!
# An integral quotient for the dyadic formula

Put X = x² and s = 2i+1. Work with K in place of the pair so there are
no inverses. For an odd x this only changes the value by a unit.
-/
namespace Detector
variable {s i v k : ℕ} {X T Y U : ℤ}

/-- Alternating quotient of X^(2i+1)+T^(2i+1) by X+T. -/
def alt (X T : ℤ) : ℕ → ℤ
  | 0 => 1
  | i+1 => X^2*alt X T i + T^(2*i+1)*(T-X)

def altB (X T : ℤ) : ℕ → ℤ
  | 0 => X*T
  | i+1 => X^2*T^2*alt X T i

theorem alt_eq (X T : ℤ) (i : ℕ) :
    (X+T)*alt X T i = X^(2*i+1)+T^(2*i+1) := by
  induction i with
  | zero => simp [alt]
  | succ i ih =>
    rw [alt]
    linear_combination X^2*ih

theorem altB_eq (X T : ℤ) (i : ℕ) :
    (X+T)*altB X T i = X^(2*i+1)*T^2+X^2*T^(2*i+1) := by
  cases i with
  | zero => rw [altB];ring
  | succ i =>
    rw [altB]
    linear_combination X^2*T^2*alt_eq X T i

theorem alt_cong {N : ℤ} (hx : X ≡ Y [ZMOD N]) (ht : T ≡ U [ZMOD N]) (i : ℕ) :
    alt X T i ≡ alt Y U i [ZMOD N] := by
  induction i with
  | zero => exact Int.ModEq.refl _
  | succ i ih => exact ((hx.pow 2).mul ih).add ((ht.pow _).mul (ht.sub hx))

theorem altB_cong {N : ℤ} (hx : X ≡ Y [ZMOD N]) (ht : T ≡ U [ZMOD N]) (i : ℕ) :
    altB X T i ≡ altB Y U i [ZMOD N] := by
  cases i with
  | zero => exact hx.mul ht
  | succ i => exact ((hx.pow 2).mul (ht.pow 2)).mul (alt_cong hx ht i)

theorem alt_odd (hx : X ≡ 1 [ZMOD 2]) (ht : T ≡ 1 [ZMOD 2]) (i : ℕ) :
    alt X T i ≡ 1 [ZMOD 2] := by
  have h : alt 1 1 i = 1 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [alt,ih]
  simpa only [h] using alt_cong hx ht i

structure Coeffs where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def coeffs (s h : ℕ) : Coeffs :=
  ⟨moment s 0 h,moment s 2 h,moment (s+2) 0 h,moment (s+2) 2 h⟩

def Coeffs.q (L : Coeffs) (i : ℕ) (X T : ℤ) :=
  (L.a+L.d*T^2)*X*alt X T i - L.b*altB X T i - L.c*alt X T (i+1)

def Coeffs.J (L : Coeffs) (T : ℤ) := L.a - (L.b+L.c)*T + L.d*T^2

theorem fixed_quotient (i h : ℕ) (x T : ℤ) :
    K (2*i+1) h x T = (x^2+T)*(coeffs (2*i+1) h).q i (x^2) T := by
  unfold K Coeffs.q coeffs
  dsimp only
  linear_combination
    -((moment (2*i+1) 0 h:ℤ)+moment (2*i+1+2) 2 h*T^2)*x^2*alt_eq (x^2) T i +
    (moment (2*i+1) 2 h:ℤ)*altB_eq (x^2) T i +
    (moment (2*i+1+2) 0 h:ℤ)*alt_eq (x^2) T (i+1)

theorem square_J (s h : ℕ) (z : ℤ) : F s h z = z^s*(coeffs s h).J (z*z) := by
  unfold F W Coeffs.J coeffs
  dsimp only
  ring

theorem q_linear (L : Coeffs) (i : ℕ) (X T : ℤ) :
    L.q i X T + T = (L.a-L.c)*(X*alt X T i) + L.d*(T^2*X*alt X T i) -
      L.b*altB X T i + L.c*((1-X)*(X*alt X T i-1)) +
      L.c*((T^(2*i+1)-1)*(X-T)) + (1-L.c)*T + L.c := by
  rw [Coeffs.q,alt]
  ring

structure Coeffs.Parity (L : Coeffs) : Prop where
  ha : L.a ≡ 1 [ZMOD 2]
  hb : 2 ∣ L.b
  hc : L.c ≡ 1 [ZMOD 2]
  hd : 2 ∣ L.d

theorem first_parity (hs : 0 < s) (v : ℕ) :
    (moment s 0 (2^v):ℤ) ≡ 1 [ZMOD 2] := by
  have H := sigma_mod_prime Nat.prime_two v hs
  rw [moment_zero,← Int.natCast_one, show (2:ℤ) = ↑(2:ℕ) by rfl,Int.natCast_modEq_iff,
    ← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
  exact H

theorem second_parity (hs : 0 < s) (hv : 0 < v) :
    (2:ℤ) ∣ moment s 2 (2^v) := by
  have hd : 2 ∣ 2^v := dvd_pow (dvd_refl _) hv.ne'
  rw [show (2:ℤ) = ↑(2:ℕ) by rfl, Int.natCast_dvd_natCast]
  by_cases h : s = 1
  · rw [h,moment_s2_first]
    exact dvd_mul_of_dvd_left hd _
  rw [moment_s2 (by omega)]
  exact dvd_mul_of_dvd_left (hd.trans (dvd_pow (dvd_refl _) (by decide : 2 ≠ 0))) _

theorem coeffs_parity (hs : 0 < s) (hv : 0 < v) : (coeffs s (2^v)).Parity :=
  ⟨first_parity hs v, second_parity hs hv,
    first_parity (show 0 < s+2 by omega) v, second_parity (show 0 < s+2 by omega) hv⟩

end Detector
