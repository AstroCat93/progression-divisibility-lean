import Detectors.LowPowers

/-!
# The low dyadic orders on even inputs

For n = Hm with H = 2^v and m odd, the three numerator values satisfy
N₃ − N₅ = (2H−4)N₁ modulo 32. The factor on the right is a multiple of 4.
-/
namespace Detector
open Finset
variable {n v x y m e s : ℕ}

theorem unit_polynomial32 (H X Y : ZMod 32) (hh : Even H)
    (hx : ∃ a, X = 1+8*a) (hy : ∃ b, Y = 1+8*b) :
    (9*X-H^2*(2*H-1)*X*Y-X^2+H^2*9*X^2*Y) -
    (X^2-H^2*9*X^2*Y-X^3+H^2*X^3*Y) =
      (2*H-4)*((2*H-1)*(1-H*Y+H^2*X*Y)-9*X) := by
  obtain ⟨u,hu⟩ := hh
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  rw [hu]
  have h0 : (32:ZMod 32) = 0 := by decide
  linear_combination
    (-512*a^3*b*u^2-64*a^3*u^2+16*a^3+960*a^2*b*u^2+120*a^2*u^2+2*a^2-
     128*a*b*u^4+128*a*b*u^3+240*a*b*u^2-16*a*u^4+16*a*u^3+30*a*u^2+
     9*a*u-7*a-16*b*u^4+24*b*u^3+4*b*u^2+2*b*u-2*u^4+3*u^3+2*u-1)*h0

theorem W_five32 (hv : 0 < v) (x y : ZMod 32) :
    W 5 (2^v) x y =
      x^5 - ((2:ZMod 32)^v)^2*9*x^5*y^2 - x^7 + ((2:ZMod 32)^v)^2*x^7*y^2 := by
  rw [W,moment_zero,moment_s2 (by decide),moment_zero,moment_shift,
    Nat.cast_mul,Nat.cast_mul,show 5-2=3 by rfl,two_sigma_three hv (by decide),
    sigma_small Nat.prime_two 5 v (by decide),sigma_small Nat.prime_two 7 v (by decide)]
  push_cast
  ring

theorem W_step32 (hv : 0 < v) (hx : x.Coprime 2) (hy : y.Coprime 2) :
    W 3 (2^v) (x:ZMod 32) y - W 5 (2^v) (x:ZMod 32) y =
      (2*(2:ZMod 32)^v-4)*W 1 (2^v) (x:ZMod 32) y := by
  rw [W_three hv (by decide),W_five32 hv,W_first,two_sigma_one,two_sigma_three hv (by decide)]
  push_cast
  have h := unit_polynomial32 _ _ _ (even_two_pow hv)
    (odd_sq_cast (R := ZMod 32) hx) (odd_sq_cast (R := ZMod 32) hy)
  linear_combination (x:ZMod 32)*h

theorem even_step32 (hv : 0 < v) (hm : m.Coprime 2) :
    (num 3 (2^v*m):ZMod 32) - num 5 (2^v*m) =
      (2*(2:ZMod 32)^v-4)*(num 1 (2^v*m):ZMod 32) := by
  have hc := hm.symm.pow_left v
  rw [num_mul _ hc,num_mul _ hc,num_mul _ hc,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro z hz
  have hh := (Nat.mem_divisorsAntidiagonal.mp hz).1
  obtain ⟨hx,hy⟩ := Nat.coprime_mul_iff_left.mp (hh ▸ hm : (z.1*z.2).Coprime 2)
  exact W_step32 hv hx hy

theorem low_even_two (hn : 0 < n) (he : e ≤ 2)
    (h1 : 2^e ∣ b 1 n) (h5 : 2^e ∣ b 5 n) (hs : Odd s) : 2^e ∣ b s n := by
  by_cases hu : n.Coprime 2
  · exact low_odd_two hu (by omega) h1 h5 hs
  by_cases hs1 : s = 1
  · rwa [hs1]
  rw [b_pp Nat.prime_two (by decide : Odd 5),cost_two (by decide)] at h5
  rw [b_pp Nat.prime_two hs,cost_two hs1]
  have hd : 2^(3+e) ∣ 32 := pow_dvd_pow 2 (show 3+e ≤ 5 by omega)
  by_cases h : s = 3
  · subst s
    obtain ⟨v,m,hv⟩ := exists_part Nat.prime_two hn
    have hp : 0 < v := by
      by_contra! hv'
      have h := hv.eq
      rw [Nat.eq_zero_of_le_zero hv',pow_zero,one_mul] at h
      exact hu (h ▸ hv.unit)
    rw [hv.eq] at h1 h5 ⊢
    rw [b_pp Nat.prime_two odd_one,cost_two_first] at h1
    have hh := congrArg (ZMod.castHom hd (ZMod (2^(3+e)))) (even_step32 hp hv.unit)
    simp only [map_natCast,map_sub,map_mul,map_ofNat,map_pow,(cast_zero_iff _ _).mpr h5,
      sub_zero] at hh
    have hc : (4:ZMod (2^(3+e))) * (num 1 (2^v*m):ZMod (2^(3+e))) = 0 := by
      rw [show (4:ZMod (2^(3+e))) = ↑(4:ℕ) by rfl,← Nat.cast_mul,cast_zero_iff,
        show 3+e = 2+(1+e) by omega,pow_add]
      exact mul_dvd_mul (dvd_refl (2^2)) h1
    rw [← cast_zero_iff,hh]
    obtain ⟨u,hu⟩ := even_two_pow (R:=ZMod (2^(3+e))) hp
    rw [hu]
    linear_combination (u-1)*hc
  obtain ⟨i,hi⟩ := hs
  rw [show s = 5+2*(i-2) by omega]
  exact ((first32 n).down hd).run h5 _

end Detector
