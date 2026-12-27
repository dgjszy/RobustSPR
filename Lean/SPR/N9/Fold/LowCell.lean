import SPR.N9.Fold.Apply

/-!
# Return the lower chart to the actual b and gain
-/
namespace SPR.N9.Fold
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet

theorem low {v a b s u : ℝ} (w : Box v u (2 * b) s)
    (ha : 1 - 2 * b * s ^ 2 * (1 - u) = a) (r l : Bool) :
    ∃ m n, 0 < m ∧ 0 ≤ n ∧ 0 ≤ total r l v a b (s ^ 2) s (1 / 2) b m n := by
  obtain ⟨m,n,hm,hn,hh⟩ := w.apply false r l
  refine ⟨m,n,hm,hn,?_⟩
  simp only [Bool.false_eq_true,↓reduceIte,lower] at hh
  let A := subAt 1 (N 1 - N 2 * .var 2 * .var 3 * (N 1 - .var 1)) (N 1) (half false r l)
  let S := subAt 3 ((Expr.var 3) ^ 2) (N 1) A
  have he : 0 ≤ value (args v u b s 0 0 m n) (subAt 4 (.var 3) (N 1) S) := by
    refine pull hh ?_ ?_ ?_
    · norm_num [value,N]
    · norm_num [value,N,args]; ring
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
  have hf : 0 ≤ value (args v u b s s 0 m n) S := by
    refine pull he ?_ ?_ ?_
    · norm_num [value,N]
    · norm_num [value,N,args]
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
  have hg : 0 ≤ value (args v u b (s ^ 2) s 0 m n) A := by
    unfold S at hf
    refine pull hf ?_ ?_ ?_
    · norm_num [value,N]
    · norm_num [value,N,args]
      rfl
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
  apply readHalf (hi := false)
  unfold A at hg
  refine pull hg ?_ ?_ ?_
  · norm_num [N,value]
  · norm_num [value,N,args]
    exact ha
  · intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
end
end SPR.N9.Fold
