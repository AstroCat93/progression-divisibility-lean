import Detectors.Chains

/-!
# Strict refinement with prescribed divisibility at any finite set of shifts
-/
namespace Detector
open Finset

variable {S : Set ℕ} {P R : Progression} {M r n : ℕ} {d : ℤ}

def Composite (n : ℕ) := ∃ x y, 1 < x ∧ 1 < y ∧ n = x*y

def Enforces (P : Progression) (d : ℤ) (M : ℕ) : Prop :=
  ∀ n, Tail P.step (P.shift+d) 0 n → Composite n ∧ ∀ s, Odd s → M ∣ b s n

theorem Enforces.dvd (H : Enforces P d M) (X : ℕ) :
    M ∣ joint P.step (P.shift+d) X := by
  apply (dvd_joint_iff P.pos).mpr
  intro s hs
  apply (dvd_g_iff P.pos hs).mpr
  exact fun n hn => (H n ⟨hn.1,Nat.zero_le _,hn.2.2⟩).2 s hs

theorem Enforces.refine (H : Enforces P d M) (h : Refines R P) : Enforces R d M :=
  fun n hn => H n (h.tail d hn)

theorem all_moments_zero (h : ∀ u v, (M:ℕ) ∣ moment u v n) (s : ℕ) :
    M ∣ num s n := by
  rw [← cast_zero_iff,cast_num]
  simp only [fun u v => (cast_zero_iff M _).mpr (h u v),sub_zero,add_zero]

theorem impose_power (hM : 0 < M) (hr : r.Prime) (hc : r.Coprime (24*M))
    (hn : 0 < n)
    (he : n ≡ r^(period (24*M) (24*M)-1) [MOD r^period (24*M) (24*M)]) :
    Composite n ∧ ∀ s, Odd s → M ∣ b s n := by
  let Q := 24*M
  let J := period Q Q
  have hQ : 0 < Q := by unfold Q; omega
  have ht := Nat.totient_pos.mpr hQ
  have hj : 3 ≤ J := by
    have h := Nat.le_mul_of_pos_left Q ht
    unfold J period
    have : 3 ≤ Q := by unfold Q; omega
    omega
  have hm : n ≡ r^(J-1)*1 [MOD r^(J-1)*r] := by
    rw [mul_one,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ J)]
    exact he
  obtain ⟨t,heq⟩ := (hm.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
  rw [heq] at hm
  have he' := Nat.ModEq.mul_left_cancel' (pow_pos hr.pos (J-1)).ne' hm
  have htr : t.Coprime r := he'.gcd_eq.trans (Nat.coprime_one_left _)
  have ht0 : 0 < t := Nat.pos_of_ne_zero (fun h => by simp [h] at heq; omega)
  constructor
  · have hy : 1 < r^(J-2) := Nat.one_lt_pow (by omega) hr.one_lt
    refine ⟨r,r^(J-2)*t,hr.one_lt,hy.trans_le (Nat.le_mul_of_pos_right _ ht0),?_⟩
    rw [heq,← mul_assoc,← pow_succ',show J-2+1 = J-1 by omega]
  · intro s hs
    rw [dvd_b hs]
    apply (mul_dvd_mul (den_dvd_24 s) (dvd_refl M)).trans
    apply all_moments_zero
    intro u v
    rw [heq,moment_mul _ _ (htr.symm.pow_left _)]
    exact dvd_mul_of_dvd_left ((cast_zero_iff _ _).mp
      (moment_zero_block hr hc (dvd_refl Q) (by omega : 0 < J) u v)) _

theorem fresh_refinement (hS : S.Infinite) (hp : ∀ r ∈ S, Nat.Prime r)
    (hu : Uses S P) (d : ℤ) (hM : 0 < M) :
    ∃ R, Refines R P ∧ P.step < R.step ∧ Uses S R ∧ Enforces R d M := by
  let Q := 24*M
  let J := period Q Q
  have hQ : 0 < Q := by unfold Q; omega
  obtain ⟨r,hmem,hr⟩ := hS.exists_gt (P.step + Q)
  have hpr := hp _ hmem
  have hra := hpr.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd P.pos h;omega)
  have hrq := hpr.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd hQ h;omega)
  have hj : 0 < J := period_pos hQ hQ
  have hJ := pow_pos hpr.pos J
  obtain ⟨a,ha⟩ := exists_rep P.pos P.shift
  obtain ⟨b,hb⟩ := exists_rep hJ (((r^(J-1) : ℕ):ℤ) - d)
  obtain ⟨C,hC,hC'⟩ := Nat.chineseRemainder (hra.symm.pow_right J) a b
  let R : Progression := ⟨P.step*r^J,C,mul_pos P.pos hJ⟩
  refine ⟨R,⟨dvd_mul_right _ _,(Int.natCast_modEq_iff.mpr hC).trans ha⟩,
    lt_mul_of_one_lt_right P.pos (Nat.one_lt_pow hj.ne' hpr.one_lt),?_,?_⟩
  · intro p hpp hd
    rcases hpp.dvd_mul.mp hd with h | h
    · exact hu _ hpp h
    rcases hpr.eq_one_or_self_of_dvd p (hpp.dvd_of_dvd_pow h) with he | he
    · exact (hpp.ne_one he).elim
    · rwa [he]
  · intro n hn
    apply impose_power hM hpr hrq hn.1
    apply Int.natCast_modEq_iff.mp
    have he := ((Int.natCast_modEq_iff.mpr hC').trans hb).add_right d
    rw [sub_add_cancel] at he
    exact (hn.2.2.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _))).trans he

theorem refine_shifts (hS : S.Infinite) (hp : ∀ r ∈ S, Nat.Prime r)
    (hu : Uses S P) (D : Finset ℤ) (hM : 0 < M) :
    ∃ R, Refines R P ∧ (D.Nonempty → P.step < R.step) ∧ Uses S R ∧
      ∀ d ∈ D, Enforces R d M := by
  induction D using Finset.induction_on with
  | empty => exact ⟨P,Refines.refl _,by simp,hu,by simp⟩
  | @insert d D _ ih =>
    obtain ⟨Q,hQ,_,huQ,hD⟩ := ih
    obtain ⟨R,hR,hlt,huR,he⟩ := fresh_refinement hS hp huQ d hM
    refine ⟨R,hR.trans hQ,fun _ => lt_of_le_of_lt (Nat.le_of_dvd Q.pos hQ.1) hlt,huR,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact he
    · exact (hD z hz).refine hR

/-- The infinite direction of Theorem 5, with the simultaneous-translates
strengthening. The prescription m i applies to the step i+1. -/
theorem infinite_shifts (hS : S.Infinite) (hp : ∀ r ∈ S, Nat.Prime r)
    (hu : Uses S P) (D : Finset ℤ) (hD : D.Nonempty) (m : ℕ → ℕ) (hm : ∀ i, 0 < m i) :
    ∃ F : ℕ → Progression, F 0 = P ∧ Nested F ∧ (∀ i, Uses S (F i)) ∧
      (∀ i, (F i).step < (F (i+1)).step) ∧
      ∀ i, ∀ d ∈ D, Enforces (F (i+1)) d (m i) := by
  let T := {Q : Progression // Uses S Q}
  have choice (i : ℕ) (Q : T) :
      ∃ R : T, Refines R.val Q.val ∧ Q.val.step < R.val.step ∧
        ∀ d ∈ D, Enforces R.val d (m i) := by
    obtain ⟨R,hr,hlt,hU,hE⟩ := refine_shifts hS hp Q.property D (hm i)
    exact ⟨⟨R,hU⟩,hr,hlt hD,hE⟩
  choose step hstep using choice
  let f : ℕ → T := Nat.rec (motive := fun _ => T) ⟨P,hu⟩ step
  refine ⟨fun i => (f i).val, by simp [f],?_,fun i => (f i).property,?_,?_⟩
  · exact fun i => (hstep i (f i)).1
  · exact fun i => (hstep i (f i)).2.1
  · exact fun i => (hstep i (f i)).2.2

theorem infinite_nesting (hS : S.Infinite) (hp : ∀ r ∈ S, Nat.Prime r)
    (hu : Uses S P) (m : ℕ → ℕ) (hm : ∀ i, 0 < m i) :
    ∃ F : ℕ → Progression, F 0 = P ∧ Nested F ∧ (∀ i, Uses S (F i)) ∧
      (∀ i, (F i).step < (F (i+1)).step) ∧
      ∀ i X, m i ∣ joint (F (i+1)).step (F (i+1)).shift X := by
  obtain ⟨F,h0,h,hU,hs,he⟩ := infinite_shifts hS hp hu {0} (by simp) m hm
  exact ⟨F,h0,h,hU,hs,fun i X => by simpa using (he i 0 (by simp)).dvd X⟩

/-- Directly exhibits the obstruction to a twin-prime inference. -/
theorem composite_pairs (P : Progression) (M : ℕ) (hM : 0 < M) :
    ∃ R, Refines R P ∧ P.step < R.step ∧
      (∀ d ∈ ({0,2} : Finset ℤ), Enforces R d M) := by
  have hS : {r : ℕ | r.Prime}.Infinite := Nat.infinite_setOf_prime
  obtain ⟨R,h,hs,_,he⟩ := refine_shifts hS (fun _ h => h)
    (show Uses {r : ℕ | r.Prime} P from fun _ h _ => h) {0,2} hM
  exact ⟨R,h,hs (by simp),he⟩

theorem long_blocks (P : Progression) (M t X : ℕ) (hM : 0 < M) :
    ∃ n, Tail P.step P.shift X n ∧
      ∀ i < t, Composite (n+P.step*i) ∧ ∀ s, Odd s → M ∣ b s (n+P.step*i) := by
  let D := (range t).image fun i => ((P.step*i:ℕ):ℤ)
  have hS : {r : ℕ | r.Prime}.Infinite := Nat.infinite_setOf_prime
  obtain ⟨R,h,_,_,he⟩ := refine_shifts hS (fun _ h => h)
    (show Uses {r : ℕ | r.Prime} P from fun _ h _ => h) D hM
  obtain ⟨x,y,_,_,hn⟩ := tail_factor R.pos R.shift X
  refine ⟨x*y,h.tail_base hn,?_⟩
  intro i hi
  have hd : ((P.step*i:ℕ):ℤ) ∈ D := mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩
  apply he _ hd
  refine ⟨lt_of_lt_of_le hn.1 (Nat.le_add_right _ _),Nat.zero_le _,?_⟩
  rw [Nat.cast_add]
  exact hn.2.2.add_right _

def UnboundedOrders (S : Set ℕ) (P : Progression) (p : ℕ) (v : Progression → ℕ) :=
  ∃ F : ℕ → Progression, F 0 = P ∧ Nested F ∧ (∀ i, Uses S (F i)) ∧
    ∀ e : ℕ, ∃ i, p^e ∣ v (F i)

theorem stable_bounded {p : ℕ} {f : ℕ → ℕ} (hp : p.Prime) (hf : ∀ i, 0 < f i)
    (hm : ∀ i j, i ≤ j → f i ∣ f j) (h : Stable f) :
    ¬ (∀ e : ℕ, ∃ i, p^e ∣ f i) := by
  obtain ⟨i,hi⟩ := h
  intro H
  obtain ⟨j,hj⟩ := H (padicValNat p (f i)+1)
  have hd : f j ∣ f i := by
    rcases le_total j i with h | h
    · exact hm _ _ h
    · rw [hi j h]
  exact ((order_eq hp (hf i)).mp rfl).2 (hj.trans hd)

theorem unbounded_joint_iff (hp : ∀ r ∈ S, Nat.Prime r) (hu : Uses S P)
    {p : ℕ} (hpr : p.Prime) (X : ℕ) :
    UnboundedOrders S P p (fun Q => joint Q.step Q.shift X) ↔ S.Infinite := by
  constructor
  · rintro ⟨F,_,h,ha,hb⟩ hf
    exact stable_bounded (f := fun i => joint (F i).step (F i).shift X) hpr
      (fun i => joint_pos (F i).pos _ _) (fun i j hij => by
        simpa using (h.later hij).joint_dvd 0 X) (finite_nesting hf h ha X).2 hb
  · intro hS
    obtain ⟨F,h0,h,ha,_,he⟩ := infinite_nesting hS hp hu (fun i => p^i) (pow_pos hpr.pos)
    exact ⟨F,h0,h,ha,fun e => ⟨e+1,he e X⟩⟩

theorem unbounded_weight_iff (hp : ∀ r ∈ S, Nat.Prime r) (hu : Uses S P)
    {p k : ℕ} (hpr : p.Prime) (hk : 6 ≤ k) (he : Even k) (X : ℕ) :
    UnboundedOrders S P p (fun Q => G k Q.step Q.shift X) ↔ S.Infinite := by
  have hs := weight_odd he hk
  constructor
  · rintro ⟨F,_,h,ha,hb⟩ hf
    exact stable_bounded (f := fun i => g (k-5) (F i).step (F i).shift X) hpr
      (fun i => g_pos (F i).pos hs _ _) (fun _ _ hij => (h.later hij).g_dvd hs X)
        ((finite_nesting hf h ha X).1 k hk he) hb
  · intro hS
    obtain ⟨F,h0,h,ha,_,hd⟩ := infinite_nesting hS hp hu (fun i => p^i) (pow_pos hpr.pos)
    exact ⟨F,h0,h,ha,fun e => ⟨e+1,(hd e X).trans (joint_dvd_g (F _).pos hs)⟩⟩

end Detector
