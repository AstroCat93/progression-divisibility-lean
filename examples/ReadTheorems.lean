import Detectors

/-!
# Five ways to use the results

Run `lake env lean examples/ReadTheorems.lean` from the root after `lake build`.
The examples are consumers of the library, outside its import graph.
They use only the public coefficients, arithmetic operations and quantifiers
in their statements. Every displayed claim below is checked by Lean.
-/

open Detector

/- 1. The example on page 1 of the review. All the coefficients here are evaluated
   directly from ordered divisor pairs, with no calls to the calculator. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
example :
    [7, 23, 39, 55, 71, 119].map (coefficient 6) = [0, 0, 3584, 7680, 0, 55296] ∧
    [7, 23, 39, 55, 71, 119].map (coefficient 8) = [0, 0, 124544, 174720, 0, 3027456] ∧
    Nat.gcd 124544 174720 = 896 ∧ Nat.gcd 896 3027456 = 128 := by
  decide +kernel

/- 2. The signed shift -9 gives the same class as 7 at step 16.
   Exactly the divisors of 128 work at all weights on any tail. -/
example (M X : ℕ) :
    (∀ k : ℕ, 6 ≤ k → Even k →
      ∀ n : ℕ, 0 < n ∧ X ≤ n ∧ (n : ℤ) ≡ -9 [ZMOD 16] → M ∣ coefficient k n)
    ↔ M ∣ 128 := by
  have hv : joint 16 (-9) X = joint 16 7 X := joint_congr (by decide)
  exact (dvd_all_weights (A:=16) (X:=X) (B:= -9) (m:=M) (by decide)).symm.trans
    (by rw [hv, (step16 X).2.2])

/- 3. The two-weight rule, in terms of divisibility of the individual coefficients.
   The same prime p is used in the step and in the test. -/
example (p α e X : ℕ) (hp : Nat.Prime p) (B : ℤ) :
    (∀ k : ℕ, 6 ≤ k → Even k →
      ∀ n : ℕ, 0 < n ∧ X ≤ n ∧ (n : ℤ) ≡ B [ZMOD (p:ℤ)^α] → p^e ∣ coefficient k n)
    ↔ ((∀ n : ℕ, 0 < n ∧ X ≤ n ∧ (n : ℤ) ≡ B [ZMOD (p:ℤ)^α] → p^e ∣ coefficient 6 n) ∧
       (∀ n : ℕ, 0 < n ∧ X ≤ n ∧ (n : ℤ) ≡ B [ZMOD (p:ℤ)^α] → p^e ∣ coefficient 10 n)) := by
  rw [← Nat.cast_pow]
  have ha : 0 < p^α := pow_pos hp.pos _
  have h₆ : 0 < g 1 (p^α) B X := g_pos ha odd_one B X
  have h₁₀ : 0 < g 5 (p^α) B X := g_pos ha (by decide) B X
  change (∀ k : ℕ, 6 ≤ k → Even k →
    ∀ n : ℕ, Tail (p^α) B X n → p^e ∣ coefficient k n) ↔
    ((∀ n : ℕ, Tail (p^α) B X n → p^e ∣ b 1 n) ∧
      (∀ n : ℕ, Tail (p^α) B X n → p^e ∣ b 5 n))
  rw [← dvd_all_weights ha, ← dvd_g_iff ha odd_one,
      ← dvd_g_iff ha (show Odd 5 by decide), ← order_ge hp (joint_pos ha B X),
      ← order_ge hp h₆, ← order_ge hp h₁₀]
  change e ≤ Estar p (p^α) B X ↔ e ≤ E p 6 (p^α) B X ∧ e ≤ E p 10 (p^α) B X
  rw [two_weights hp, le_min_iff]

/- 4. A composite-step failure. The two weights always pass at 13.
   Every tail still contains an input where weight 8 fails. -/
example (B : ℤ) (hb : B = 56 ∨ B = 88) (X : ℕ) :
    (∀ n : ℕ, 0 < n ∧ X ≤ n ∧ (n : ℤ) ≡ B [ZMOD 208] →
      13 ∣ coefficient 6 n ∧ 13 ∣ coefficient 10 n) ∧
    (∃ n : ℕ, 0 < n ∧ X ≤ n ∧ (n : ℤ) ≡ B [ZMOD 208] ∧ ¬ 13 ∣ coefficient 8 n) := by
  obtain ⟨h₆,h₈,h₁₀,_⟩ := step208 hb X
  have ha : 0 < (208:ℕ) := by decide
  have first : 13 ∣ g 1 208 B X := by
    change 13 ∣ G 6 208 B X
    rw [h₆]
    decide
  have next : 13 ∣ g 5 208 B X := by
    change 13 ∣ G 10 208 B X
    rw [h₁₀]
    decide
  constructor
  · exact fun n hn => ⟨(dvd_g_iff ha odd_one).mp first n hn,
      (dvd_g_iff ha (show Odd 5 by decide)).mp next n hn⟩
  · by_contra hn
    have bad : 13 ∣ g 3 208 B X := by
      apply (dvd_g_iff ha (show Odd 3 by decide)).mpr
      intro n h
      by_contra hd
      exact hn ⟨n,h.1,h.2.1,h.2.2,hd⟩
    change 13 ∣ G 8 208 B X at bad
    rw [h₈] at bad
    exact (by decide : ¬ 13 ∣ 5) bad

/- 5. Fix a positive modulus before choosing the inputs. Even arbitrarily
   late pairs in the chosen class can both be composite while passing every
   divisibility test for that modulus. -/
example (A M X : ℕ) (B : ℤ) (ha : 0 < A) (hm : 0 < M) :
    ∃ n : ℕ, 0 < n ∧ X ≤ n ∧ (n : ℤ) ≡ B [ZMOD (A:ℤ)] ∧
      (∃ x y : ℕ, 1 < x ∧ 1 < y ∧ n = x*y) ∧
      (∃ x y : ℕ, 1 < x ∧ 1 < y ∧ n+2 = x*y) ∧
      ∀ k : ℕ, 6 ≤ k → Even k → M ∣ coefficient k n ∧ M ∣ coefficient k (n+2) := by
  obtain ⟨R,href,_,h⟩ := composite_pairs ⟨A,B,ha⟩ M hm
  obtain ⟨u,v,_,_,hn⟩ := tail_factor R.pos R.shift X
  obtain ⟨hpos,hX,hc⟩ := href.tail_base hn
  have h0 : Tail R.step (R.shift+0) 0 (u*v) := by
    rw [add_zero]
    exact ⟨hn.1, Nat.zero_le _, hn.2.2⟩
  have h2 : Tail R.step (R.shift+2) 0 (u*v+2) := by
    refine ⟨by omega, Nat.zero_le _, ?_⟩
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact hn.2.2.add_right 2
  obtain ⟨hc0,hd0⟩ := h 0 (by simp) _ h0
  obtain ⟨hc2,hd2⟩ := h 2 (by simp) _ h2
  exact ⟨_,hpos,hX,hc,hc0,hc2,fun k hk he =>
    ⟨hd0 _ (weight_odd he hk),hd2 _ (weight_odd he hk)⟩⟩
