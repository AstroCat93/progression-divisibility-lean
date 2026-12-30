import Detectors.Refinement

/-!
# An optional strengthening of the nesting conclusion

Even if the text about intersections is read as requiring an empty
intersection, the infinite-set construction can meet that requirement.
-/
namespace Detector
variable {S : Set ℕ} {P : Progression}

theorem empty_shifted (hS : S.Infinite) (hp : ∀ r ∈ S, Nat.Prime r)
    (hu : Uses S P) (D : Finset ℤ) (hD : D.Nonempty) (m : ℕ → ℕ) (hm : ∀ i, 0 < m i) :
    ∃ F : ℕ → Progression, F 0 = P ∧ Nested F ∧ (∀ i, Uses S (F i)) ∧
      (∀ i, (F i).step < (F (i+1)).step) ∧
      (∀ i, ∀ d ∈ D, Enforces (F (i+1)) d (m i)) ∧
      ∀ d ∈ D, ¬∃ n, ∀ i, Tail (F i).step ((F i).shift+d) 0 n := by
  obtain ⟨F,h0,h,hU,hlt,hall⟩ := infinite_shifts hS hp hu D hD (fun i => (i+1)*m i)
    (fun i => Nat.mul_pos (Nat.succ_pos _) (hm i))
  refine ⟨F,h0,h,hU,hlt,?_,?_⟩
  · intro i d hd n hn
    obtain ⟨hc,hh⟩ := hall i d hd n hn
    exact ⟨hc,fun s hs => (dvd_mul_left _ _).trans (hh s hs)⟩
  · rintro d hd ⟨n,hn⟩
    obtain ⟨hc,hh⟩ := hall (b 1 n) d hd n (hn _)
    have hb : 0 < b 1 n := by
      obtain ⟨x,y,hx,hy,rfl⟩ := hc
      exact b_pos_mul odd_one hx hy
    have hn' : b 1 n + 1 ∣ b 1 n := (dvd_mul_right _ _).trans (hh 1 odd_one)
    exact Nat.not_succ_le_self _ (Nat.le_of_dvd hb hn')

theorem empty_nesting (hS : S.Infinite) (hp : ∀ r ∈ S, Nat.Prime r)
    (hu : Uses S P) (m : ℕ → ℕ) (hm : ∀ i, 0 < m i) :
    ∃ F : ℕ → Progression, F 0 = P ∧ Nested F ∧ (∀ i, Uses S (F i)) ∧
      (∀ i, (F i).step < (F (i+1)).step) ∧
      (∀ i X, m i ∣ joint (F (i+1)).step (F (i+1)).shift X) ∧
      ¬∃ n, ∀ i, Tail (F i).step (F i).shift 0 n := by
  obtain ⟨F,h0,h,hU,hlt,hall,hempty⟩ := empty_shifted hS hp hu {0}
    (Finset.singleton_nonempty _) m hm
  refine ⟨F,h0,h,hU,hlt,fun i X => ?_,?_⟩
  · simpa only [add_zero] using (hall i 0 (Finset.mem_singleton_self _)).dvd X
  · simpa only [add_zero] using hempty 0 (Finset.mem_singleton_self _)

end Detector
