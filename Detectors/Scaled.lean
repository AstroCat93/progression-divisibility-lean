import Detectors.Geometric
import Detectors.Dyadic

/-!
# Scaling all four coordinates simultaneously

Auxiliary lemmas for exact odd values and for the exact q² formula.
-/
namespace Detector
open Finset
variable {q N u v n h Q A X : ℕ} {B : ℤ}

theorem scale_num (s : ℕ) (hc : h.Coprime n)
    (H : ∀ u v : ℕ, (moment u v h : ZMod Q) = N) :
    num s (h*n) ≡ N*num s n [MOD Q] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [cast_num,moment_mul _ _ hc,Nat.cast_mul,H]
  ring

theorem prime_power_scales (hq : q.Prime) (hc : q ≡ 1 [MOD Q]) (hN : 0 < N)
    (u v : ℕ) : (moment u v (q^(N-1)) : ZMod Q) = N := by
  have he : (q:ZMod Q) = 1 := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hc).trans Nat.cast_one
  rw [moment_pp u v hq,Nat.sub_add_cancel hN,Nat.cast_sum]
  simp [he]

theorem divide_scaled (hN : 0 < N) (he : num 1 h ≡ N*num 1 n [MOD 72*N])
    {p : ℕ} (hp : p ∣ 12) (hd : N*p ∣ b 1 h) : p ∣ b 1 n := by
  have hm : den 1*(N*p) ∣ 72*N := by
    change 6*(N*p) ∣ _
    rw [mul_left_comm,show 72*N = N*(6*12) by ring]
    exact mul_dvd_mul (dvd_refl _) (mul_dvd_mul (dvd_refl _) hp)
  have hz := (he.dvd_iff hm).mp ((dvd_b odd_one h _).mp hd)
  rw [mul_left_comm,Nat.mul_dvd_mul_iff_left hN] at hz
  exact (dvd_b odd_one n _).mpr hz

theorem line_reduced (hq : q.Prime) (h3 : 3 ≤ q) (v : ℕ) :
    Reduced (q*q^v) ((2*q^v:ℕ):ℤ) (q^v) q 1 2 := by
  refine ⟨pow_pos hq.pos _,hq.pos,zero_lt_one,by ring,by rw [mul_comm (q^v) 2],
    fun _ hp hd => hp.dvd_of_dvd_pow hd,small_unit hq (by decide) (by omega),one_dvd _⟩

theorem plain_reduced (hq : q.Prime) (h3 : 3 ≤ q) :
    Reduced q 2 1 q 1 2 := by
  simpa using line_reduced hq h3 0

theorem scaled_lower (hq : q.Prime) (h3 : 3 ≤ q) (hN : 0 < N) (hc : q ≡ 1 [MOD 72*N])
    (X : ℕ) : N ∣ joint (q*q^(N-1)) ((2*q^(N-1):ℕ):ℤ) X := by
  have H := line_reduced hq h3 (N-1)
  apply (dvd_joint_iff H.pos).mpr
  intro s hs
  apply (dvd_g_iff H.pos hs).mpr
  intro m hm
  obtain ⟨_,t,_,rfl,he,_⟩ := H.index.mp hm
  have ht : t.Coprime q := he.gcd_eq.trans H.cop
  have h := scale_num s (ht.symm.pow_left (N-1)) (prime_power_scales hq hc hN)
  have hd : den s ∣ 72 := (den_dvd_24 s).trans (by decide)
  rw [dvd_b hs, h.dvd_iff (mul_dvd_mul hd (dvd_refl N)), mul_comm (den s)]
  exact mul_dvd_mul (dvd_refl _) (den_dvd_num hs _)

theorem scaled_small (hq : q.Prime) (h3 : 3 ≤ q) (hN : 0 < N) (hc : q ≡ 1 [MOD 72*N])
    {p : ℕ} (hp : p ∣ 12) (hd : N*p ∣ joint (q*q^(N-1)) ((2*q^(N-1):ℕ):ℤ) X) :
    p ∣ g 1 q 2 0 := by
  have H := line_reduced hq h3 (N-1)
  have hg := hd.trans (joint_dvd_g H.pos odd_one)
  rw [g_tail H.pos odd_one _ X 0, dvd_g_iff H.pos odd_one] at hg
  apply (dvd_g_iff hq.pos odd_one).mpr
  intro n hn
  obtain ⟨_,t,ht,hnt,he,_⟩ := (plain_reduced hq h3).index.mp hn
  rw [one_mul] at hnt
  subst n
  have hu : t.Coprime q := he.gcd_eq.trans H.cop
  have he' := scale_num 1 (hu.symm.pow_left (N-1)) (prime_power_scales hq hc hN)
  exact divide_scaled hN he' hp (hg _ (H.index.mpr ⟨Nat.zero_le _,t,ht,rfl,he,one_dvd _⟩))

/-- A useful simplification. If M divides both σ₁(q^(N−1)) and σ_N(q^(N−1)),
then q^N is 1 modulo M, so the second sum equals N modulo M. -/
theorem odd_sigma_upper (hq : q.Prime) (hN : 0 < N)
    (h1 : Q ∣ sigma 1 (q^(N-1))) (hn : Q ∣ sigma N (q^(N-1))) : Q ∣ N := by
  have hqN : (q:ZMod Q)^N = 1 := by
    have h := sigma_geom (R := ZMod Q) hq 1 (N-1)
    rw [(cast_zero_iff _ _).mpr h1,mul_zero,pow_one,pow_one,← pow_succ',
      Nat.sub_add_cancel hN] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hm := (cast_zero_iff _ _).mpr hn
  rw [sigma_pp _ hq,Nat.sub_add_cancel hN,Nat.cast_sum] at hm
  simp only [Nat.cast_pow,hqN,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hm
  exact (cast_zero_iff _ _).mp hm

end Detector
