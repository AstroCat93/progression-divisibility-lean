import Detectors.Period

/-!
# Nonreduced residue classes

The data of a reduction are kept explicit. This is convenient for specializing
the formula to prime powers, and makes it possible to certify an individual
class without computing the factorization of the residual factors.
-/
namespace Detector

variable {A U a L C m n p d R j w Q s X : ℕ} {B : ℤ}

def Supported (U a : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ U → p ∣ a

structure Reduced (A : ℕ) (B : ℤ) (U a L C : ℕ) : Prop where
  up : 0 < U
  ap : 0 < a
  lp : 0 < L
  step : A = U*(a*L)
  shift : ((U*C : ℕ) : ℤ) ≡ B [ZMOD (A : ℤ)]
  fixed : Supported U a
  cop : C.Coprime a
  lower : L ∣ C

theorem Supported.coprime (h : Supported U a) (hm : m.Coprime a) : U.Coprime m := by
  apply Nat.coprime_of_dvd
  intro r hr hd he
  exact (hr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left he hm)) (h r hr hd)

theorem split_support (a D : ℕ) (hD : 0 < D) :
    ∃ U L, D = U*L ∧ Supported U a ∧ L.Coprime a := by
  have hOne : Supported 1 a := fun _ hp hd => (hp.not_dvd_one hd).elim
  induction D using Nat.recOnMul with
  | h0 => omega
  | h1 => exact ⟨1,1,rfl,hOne,Nat.coprime_one_left _⟩
  | hp r hr =>
    by_cases h : r ∣ a
    · refine ⟨r,1,(mul_one r).symm,?_,Nat.coprime_one_left _⟩
      intro p hp hd
      rcases hr.eq_one_or_self_of_dvd p hd with he | he
      · exact (hp.ne_one he).elim
      · rwa [he]
    · exact ⟨1,r,(one_mul r).symm,hOne,hr.coprime_iff_not_dvd.mpr h⟩
  | h x y hx hy =>
    obtain ⟨u,l,hu,hs,hl⟩ := hx (Nat.pos_of_ne_zero (fun h => by simp [h] at hD))
    obtain ⟨v,k,hv,ht,hk⟩ := hy (Nat.pos_of_ne_zero (fun h => by simp [h] at hD))
    refine ⟨u*v,l*k,by rw [hu,hv]; ring,?_,Nat.coprime_mul_iff_left.mpr ⟨hl,hk⟩⟩
    intro r hr hd
    exact (hr.dvd_mul.mp hd).elim (hs r hr) (ht r hr)

theorem exists_reduced (hA : 0 < A) (B : ℤ) : ∃ U a L C, Reduced A B U a L C := by
  obtain ⟨b,hb⟩ := exists_rep hA B
  let D := A.gcd b
  have hD : 0 < D := Nat.gcd_pos_of_pos_left b hA
  let a := A/D
  let c := b/D
  have ha : D*a = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hc : D*c = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hca : c.Coprime a := (Nat.coprime_div_gcd_div_gcd hD).symm
  obtain ⟨U,L,he,hU,hL⟩ := split_support a D hD
  refine ⟨U,a,L,L*c, ?_, ?_, ?_, ?_, ?_, hU, Nat.coprime_mul_iff_left.mpr ⟨hL,hca⟩,
    dvd_mul_right _ _⟩
  · exact Nat.pos_of_dvd_of_pos (show U ∣ D from ⟨L,he⟩) hD
  · exact Nat.pos_of_dvd_of_pos (show a ∣ A by rw [← ha]; exact dvd_mul_left _ _) hA
  · exact Nat.pos_of_dvd_of_pos (show L ∣ D by rw [he]; exact dvd_mul_left _ _) hD
  · calc A = D*a := ha.symm
         _ = _ := by rw [he]; ring
  · rwa [← mul_assoc, ← he, hc]

theorem Reduced.pos (H : Reduced A B U a L C) : 0 < A := by
  rw [H.step]
  exact mul_pos H.up (mul_pos H.ap H.lp)

theorem Reduced.la (H : Reduced A B U a L C) : L.Coprime a :=
  Nat.Coprime.of_dvd_left H.lower H.cop

theorem Reduced.index (H : Reduced A B U a L C) :
    Tail A B X n ↔ X ≤ n ∧ ∃ m, 0 < m ∧ n = U*m ∧ m ≡ C [MOD a] ∧ L ∣ m := by
  rw [← tail_congr H.shift, Tail.ofNat, H.step]
  constructor
  · rintro ⟨hn,hx,hm⟩
    obtain ⟨m,rfl⟩ := (hm.dvd_iff (dvd_mul_right U _)).mpr (dvd_mul_right U C)
    have ht := Nat.ModEq.mul_left_cancel' H.up.ne' hm
    exact ⟨hx,m,Nat.pos_of_ne_zero (fun h => by simp [h] at hn),rfl,
       ht.of_dvd (dvd_mul_right _ _), (ht.dvd_iff (dvd_mul_left _ _)).mpr H.lower⟩
  · rintro ⟨hx,m,hm,rfl,he,hd⟩
    refine ⟨mul_pos H.up hm,hx,Nat.ModEq.mul_left' _ ?_⟩
    exact (Nat.modEq_and_modEq_iff_modEq_mul H.la.symm).mp
      ⟨he,(Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr H.lower).symm⟩

/-- The exact p-part of L is p^d. -/
structure Part (p L d R : ℕ) : Prop where
  eq : L = p^d * R
  unit : R.Coprime p

theorem exists_part (hp : p.Prime) (hL : 0 < L) : ∃ d R, Part p L d R := by
  obtain ⟨d,R,hR,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hL.ne' p hp.ne_one
  exact ⟨d,R,he,(hp.coprime_iff_not_dvd.mpr hR).symm⟩

theorem Part.order (H : Part p L d R) (hp : p.Prime) (hL : 0 < L) :
    padicValNat p L = d := by
  letI : Fact p.Prime := ⟨hp⟩
  refine le_antisymm ?_ ((padicValNat_dvd_iff_le hL.ne').mp ⟨R,H.eq⟩)
  have h : p^padicValNat p L ∣ p^d * R := H.eq ▸ pow_padicValNat_dvd
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    ((H.unit.symm.pow_left _).dvd_of_dvd_mul_right h)

def Admissible (p a d j : ℕ) := d ≤ j ∧ (p ∣ a → j = 0)

theorem Reduced.part_index (H : Reduced A B U a L C) (hp : p.Prime)
    (hl : Part p L d R) (hn : Tail A B X n) (w : ℕ) :
    ∃ j t, Admissible p a d j ∧ n = U*p^j*t ∧
      (U*p^j).Coprime t ∧ t.Coprime (a*p^w) ∧ p^j*t ≡ C [MOD a] := by
  obtain ⟨_,m,hm,hn',he,hd⟩ := H.index.mp hn
  obtain ⟨j,t,hpt,ht⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hcp := hp.coprime_iff_not_dvd.mpr hpt
  have hc : m.Coprime a := he.gcd_eq.trans H.cop
  rw [ht] at hc hd he hn'
  have ⟨hca,hct⟩ := Nat.coprime_mul_iff_left.mp hc
  have hd' : p^d ∣ p^j*t := (show p^d ∣ L from ⟨_,hl.eq⟩).trans hd
  have hdj := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    ((hcp.pow_left _).dvd_of_dvd_mul_right hd')
  refine ⟨j,t,⟨hdj,?_⟩, by rw [hn',mul_assoc],
    Nat.coprime_mul_iff_left.mpr ⟨H.fixed.coprime hct,hcp.pow_left _⟩,
    hct.mul_right (hcp.symm.pow_right _),he⟩
  intro hpa
  by_contra hj
  exact hp.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left (dvd_pow (dvd_refl p) hj) hca) hpa

/-- Numerator divisibility on a tail. -/
def Vanish (s A : ℕ) (B : ℤ) (X Q : ℕ) := ∀ n, Tail A B X n → Q ∣ num s n

theorem Vanish.all (h : Vanish s A B X Q) (hA : 0 < A) (hQ : 0 < Q)
    (hn : Tail A B 0 n) : Q ∣ num s n := by
  obtain ⟨m,hm,hx,_,he,hc⟩ := move_index hA hQ s X zero_lt_one
    (Nat.coprime_one_left _) hn.1
  exact (cast_zero_iff _ _).mp (hc.symm.trans ((cast_zero_iff _ _).mpr
    (h m ⟨hm,hx,(Int.natCast_modEq_iff.mpr he).trans hn.2.2⟩)))

theorem Reduced.free_input (H : Reduced A B U a L C) (hp : p.Prime)
    (hl : Part p L d R) (hj : d ≤ j) (h : Vanish s A B X (p^w))
    {t : ℕ} (ht : 0 < t) (he : p^j*t ≡ C [MOD a]) :
    p^w ∣ num s (U*p^j*t) := by
  let q := p^w
  have hQ : 0 < q := pow_pos hp.pos _
  have hpj := pow_pos hp.pos j
  have hR : 0 < R := Nat.pos_of_dvd_of_pos
    (show R ∣ L by rw [hl.eq]; exact dvd_mul_left _ _) H.lp
  have hra : R.Coprime a := Nat.Coprime.of_dvd_left
    (show R ∣ L by rw [hl.eq]; exact dvd_mul_left _ _) H.la
  have hc := hra.mul_right (hl.unit.pow_right w)
  have hL := mul_pos H.ap hQ
  let J := period (a*q) q
  have hJ : 0 < J := period_pos hL hQ
  have hm : 0 < U*p^j*t := mul_pos (mul_pos H.up hpj) ht
  have hm' : Tail A B 0 (U*p^j*t*R^J) := by
    refine H.index.mpr ⟨Nat.zero_le _,p^j*t*R^J,by positivity,
      by simp only [mul_assoc],?_,?_⟩
    · have h1 : R^J ≡ 1 [MOD a] := (period_modeq hc q).of_dvd (dvd_mul_right _ _)
      simpa only [mul_one] using he.mul h1
    · rw [hl.eq]
      exact mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _) (dvd_pow (dvd_refl _) hJ.ne')
  have hz := (cast_zero_iff _ _).mpr (h.all H.pos hQ hm')
  rw [← cast_zero_iff]
  exact (num_adjoin hL (dvd_mul_left q a) s hR hc hm).symm.trans hz

end Detector
