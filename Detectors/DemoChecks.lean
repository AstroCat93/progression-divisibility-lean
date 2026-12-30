import Detectors.Requests
import Detectors.Numerical
import Detectors.Lower94208

/-!
# A proof for each example passed to the real calculator

The numerical labels in the actual list are consequences of gcd theorems,
independently of evaluating the calculator on them.
-/
namespace Detector

def AllCorrect (X : ℕ) : List (String × ℕ × ℤ × ℕ) → Prop
  | [] => True
  | (k,a,b,n) :: rest => Correct X k a b n ∧ AllCorrect X rest

theorem member_correct {X a n : ℕ} {k : String} {b : ℤ} {L : List (String × ℕ × ℤ × ℕ)}
    (h : AllCorrect X L) (hr : (k,a,b,n) ∈ L) : Correct X k a b n := by
  induction L with
  | nil => exact (List.not_mem_nil hr).elim
  | cons r L ih =>
    rcases r with ⟨k',a',b',n'⟩
    rw [AllCorrect] at h
    rcases List.mem_cons.mp hr with he|he
    · cases he
      exact h.1
    exact ih h.2 he

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem all_correct (X : ℕ) : AllCorrect X examples := by
  have a := step16 X
  have negative : joint 16 (-9) X = 128 :=
    (joint_congr (by decide : (-9:ℤ) ≡ 7 [ZMOD ↑(16:ℕ)])).trans a.2.2
  have c := sharp5040 X
  have d := step56 X
  have e := step208 (B:=56) (.inl rfl) X
  have f := step208 (B:=88) (.inr rfl) X
  have g := step288 X
  have h := step96 X
  have i := step512 X
  have j := exact81 X
  have l := step81 X
  have m := deep_exact X
  have o := four_weights_2048 X
  have u := table94208 (r:=3072) (.inl rfl) X
  have v := table94208 (r:=7168) (.inr rfl) X
  simp only [examples,AllCorrect]
  exact ⟨⟨by decide,.inr ⟨by decide,6,by decide,by decide,by decide,a.1⟩⟩,
    ⟨by decide,.inl ⟨rfl,a.2.2⟩⟩,
    ⟨by decide,.inl ⟨rfl,negative⟩⟩,
    ⟨by decide,.inr ⟨by decide,6,by decide,by decide,by decide,c.1⟩⟩,
    ⟨by decide,.inl ⟨rfl,c.2⟩⟩,
    ⟨by decide,.inr ⟨by decide,10,by decide,by decide,by decide,d.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,10,by decide,by decide,by decide,d.2⟩⟩,
    ⟨by decide,.inl ⟨rfl,joint_zero_class (by decide) (by decide) X⟩⟩,
    ⟨by decide,.inr ⟨by decide,6,by decide,by decide,by decide,e.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,8,by decide,by decide,by decide,e.2.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,10,by decide,by decide,by decide,e.2.2.1⟩⟩,
    ⟨by decide,.inl ⟨rfl,e.2.2.2⟩⟩,
    ⟨by decide,.inr ⟨by decide,6,by decide,by decide,by decide,f.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,8,by decide,by decide,by decide,f.2.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,10,by decide,by decide,by decide,f.2.2.1⟩⟩,
    ⟨by decide,.inl ⟨rfl,f.2.2.2⟩⟩,
    ⟨by decide,.inr ⟨by decide,6,by decide,by decide,by decide,g.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,8,by decide,by decide,by decide,g.2.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,10,by decide,by decide,by decide,g.2.2⟩⟩,
    ⟨by decide,.inl ⟨rfl,h.1⟩⟩,
    ⟨by decide,.inl ⟨rfl,h.2⟩⟩,
    ⟨by decide,.inl ⟨rfl,i.2.2.2⟩⟩,
    ⟨by decide,.inr ⟨by decide,6,by decide,by decide,by decide,j.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,10,by decide,by decide,by decide,l.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,6,by decide,by decide,by decide,j.2⟩⟩,
    ⟨by decide,.inr ⟨by decide,10,by decide,by decide,by decide,l.2⟩⟩,
    ⟨by decide,.inr ⟨by decide,6,by decide,by decide,by decide,i.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,8,by decide,by decide,by decide,i.2.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,10,by decide,by decide,by decide,i.2.2.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,8,by decide,by decide,by decide,a.2.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,40,by decide,by decide,by decide,m.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,54,by decide,by decide,by decide,m.2⟩⟩,
    ⟨by decide,.inr ⟨by decide,6,by decide,by decide,by decide,o.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,8,by decide,by decide,by decide,o.2.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,10,by decide,by decide,by decide,o.2.2.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,12,by decide,by decide,by decide,o.2.2.2.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,14,by decide,by decide,by decide,o.2.2.2.2.1⟩⟩,
    ⟨by decide,.inl ⟨rfl,o.2.2.2.2.2⟩⟩,
    ⟨by decide,.inr ⟨by decide,6,by decide,by decide,by decide,u.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,8,by decide,by decide,by decide,u.2.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,10,by decide,by decide,by decide,u.2.2.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,12,by decide,by decide,by decide,u.2.2.2.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,14,by decide,by decide,by decide,u.2.2.2.2.1⟩⟩,
    ⟨by decide,.inl ⟨rfl,u.2.2.2.2.2⟩⟩,
    ⟨by decide,.inr ⟨by decide,6,by decide,by decide,by decide,v.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,8,by decide,by decide,by decide,v.2.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,10,by decide,by decide,by decide,v.2.2.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,12,by decide,by decide,by decide,v.2.2.2.1⟩⟩,
    ⟨by decide,.inr ⟨by decide,14,by decide,by decide,by decide,v.2.2.2.2.1⟩⟩,
    ⟨by decide,.inl ⟨rfl,v.2.2.2.2.2⟩⟩,
    trivial⟩

theorem examples_correct {k : String} {a n : ℕ} {b : ℤ} (h : (k,a,b,n) ∈ examples) (X : ℕ) :
    Correct X k a b n ∧ evaluate k a b = some n := by
  have hh := member_correct (all_correct X) h
  exact ⟨hh,hh.result⟩

end Detector
