import SPR.N9.Fold.Evaluation
import SPR.N9.Fold.Higher

/-!
# Pull the two multipliers off the transformed expression
-/
namespace SPR.N9.Fold
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet

theorem Box.apply {v a b c : ℝ} (w : Box v a b c) (hi r l : Bool) :
    ∃ m n, 0 < m ∧ 0 ≤ n ∧ 0 ≤ value (args v a b c 0 0 m n)
      (if hi then higher r l else lower r l) := by
  let m := 1 + linear (premium hi r l) v a b c
  let n := (support hi r l).read v a b c
  refine ⟨m,n,add_pos_of_pos_of_nonneg one_pos (w.pos _),w.nonneg _,?_⟩
  have hh := closed4 (checks hi r l) w.h₀ w.h₁ w.h₂ w.h₃
  unfold blend at hh
  have he : 0 ≤ value (args v a b c 0 0 0 n)
      (subAt 6 (N 1 + linear (premium hi r l) (.var 0) (.var 1) (.var 2) (.var 3)) (N 1)
        (if hi then higher r l else lower r l)) := by
    refine pull hh ?_ ?_ ?_
    · norm_num [N,value]
    · rw [readMult]
      simp only [value,N,args,Nat.cast_one,mul_one,n]
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
  refine pull he ?_ ?_ ?_
  · norm_num [N,value]
  · rw [show value (args v a b c 0 0 0 n) (N 1) = 1 by simp [N,value],mul_one]
    change value (args v a b c 0 0 0 n) (N 1) + linear (premium hi r l) v a b c = m
    simp [value,N,m]
  · intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)

theorem readHalf {hi r l : Bool} {v a b Y s m n : ℝ}
    (h : 0 ≤ value (args v a b Y s 0 m n) (half hi r l)) :
    0 ≤ total r l v a b Y s (if hi then b else 1 / 2) (if hi then 1 / 2 else b) m n := by
  have he : 0 ≤ value (args v a b Y s (1 / 2) m n) (source hi r l) := by
    unfold half at h
    refine pull h ?_ ?_ ?_
    · norm_num [value,N]
    · norm_num [value,N,args]
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
  cases hi <;> cases r <;> cases l <;> exact he
end
end SPR.N9.Fold
