import Detectors.Quotient

/-!
# The two odd slopes at the prime 2

Flatness of Q+T on simultaneous odd lifts gives the extra digit needed
when the minimizing first factor changes in the last lift.
-/
namespace Detector
variable {i k : ℕ} {X T Y U A B : ℤ} {L : Coeffs}

theorem twice_cong (ha : 2 ∣ A) (hx : X ≡ Y [ZMOD (2:ℤ)^k]) :
    A*X ≡ A*Y [ZMOD (2:ℤ)^(k+1)] := by
  rw [pow_succ']
  exact (hx.mul_left' (c:=A)).of_dvd (mul_dvd_mul ha (dvd_refl _))

theorem bilinear_cong (ha : 2 ∣ X) (hb : 2 ∣ U)
    (hx : X ≡ Y [ZMOD (2:ℤ)^k]) (ht : T ≡ U [ZMOD (2:ℤ)^k]) :
    X*T ≡ Y*U [ZMOD (2:ℤ)^(k+1)] := by
  apply (twice_cong ha ht).trans
  rw [mul_comm X,mul_comm Y]
  exact twice_cong hb hx

theorem q_flat (hL : L.Parity) (i : ℕ) (hx : X ≡ Y [ZMOD (2:ℤ)^k])
    (ht : T ≡ U [ZMOD (2:ℤ)^k]) (hx' : X ≡ 1 [ZMOD 2]) (ht' : T ≡ 1 [ZMOD 2])
    (hy' : Y ≡ 1 [ZMOD 2]) (hu' : U ≡ 1 [ZMOD 2]) :
    L.q i X T + T ≡ L.q i Y U + U [ZMOD (2:ℤ)^(k+1)] := by
  have hr := alt_cong hx ht i
  have hra := hx.mul hr
  have h1 : 2 ∣ L.a - L.c := Int.modEq_iff_dvd.mp (hL.hc.trans hL.ha.symm)
  have h2 := Int.modEq_iff_dvd.mp hx'
  have h3 : 2 ∣ Y*alt Y U i-1 := by
    apply Int.modEq_iff_dvd.mp
    simpa only [one_mul] using (hy'.mul (alt_odd hy' hu' i)).symm
  have h4 : 2 ∣ T^(2*i+1)-1 := by
    apply Int.modEq_iff_dvd.mp
    simpa only [one_pow] using (ht'.pow (2*i+1)).symm
  have h5 : 2 ∣ Y-U := Int.modEq_iff_dvd.mp (hu'.trans hy'.symm)
  rw [q_linear,q_linear]
  have hmain := ((twice_cong h1 hra).add
    (twice_cong hL.hd (((ht.pow 2).mul hx).mul hr))).sub
    (twice_cong hL.hb (altB_cong hx ht i))
  exact ((hmain.add
    ((bilinear_cong h2 h3 (hx.sub_left 1) (hra.sub_right 1)).mul_left L.c)).add
    ((bilinear_cong h4 h5 ((ht.pow _).sub_right 1) (hx.sub ht)).mul_left L.c)).add
    (twice_cong (Int.modEq_iff_dvd.mp hL.hc) ht) |>.add_right L.c

theorem J_flat (hL : L.Parity) (ht : T ≡ U [ZMOD (2:ℤ)^k]) :
    L.J T + T ≡ L.J U + U [ZMOD (2:ℤ)^(k+1)] := by
  have h : 2 ∣ (1-L.c)-L.b := dvd_sub (Int.modEq_iff_dvd.mp hL.hc) hL.hb
  have e (x : ℤ) : L.J x + x = L.a + (1-L.c-L.b)*x + L.d*x^2 := by unfold Coeffs.J;ring
  rw [e,e]
  exact ((twice_cong h ht).add_left _).add (twice_cong hL.hd (ht.pow _))

theorem forget_slope (ht : T ≡ U [ZMOD (2:ℤ)^k])
    (he : A+T ≡ B+U [ZMOD (2:ℤ)^(k+1)]) : A ≡ B [ZMOD (2:ℤ)^k] := by
  have h := (he.of_dvd (pow_dvd_pow (2:ℤ) (Nat.le_succ k))).sub ht
  simpa only [add_sub_cancel_right] using h

theorem slope_obstruction (ht : ¬T ≡ U [ZMOD (2:ℤ)^(k+1)])
    (he : A+T ≡ B+U [ZMOD (2:ℤ)^(k+1)]) (ha : Depth 2 (k+1) A)
    (hb : Depth 2 (k+1) B) : False := by
  have h := (Int.modEq_zero_iff_dvd.mpr ha).trans (Int.modEq_zero_iff_dvd.mpr hb).symm
  exact ht (by simpa only [add_sub_cancel_left] using he.sub h)

end Detector
