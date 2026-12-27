import SPR.N9.Fold.Apply

/-!
# Return the upper chart to the gain and its lower square root approximation
-/
namespace SPR.N9.Fold
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet

def approx (y : ℝ) := 4 * y * (1 + y) / (1 + 6 * y + y ^ 2)

theorem high {v a b Y t u z : ℝ} (w : Box v a z u)
    (hb : b * (1 + t) = 1) (ht : 3 + 4 * z = 7 * t) (htp : 0 < t)
    (hy : 1 - a * t ^ 2 * u = Y) (hp : 0 < Y) (r l : Bool) :
    ∃ m n, 0 < m ∧ 0 ≤ n ∧ 0 ≤ total r l v a b Y (approx Y) b (1 / 2) m n := by
  obtain ⟨m,n,hm,hn,hh⟩ := w.apply true r l
  refine ⟨m,n,hm,hn,?_⟩
  simp only [↓reduceIte,higher] at hh
  let y := Expr.var 3
  let S := subAt 4 (N 4 * y * (N 1 + y)) (N 1 + N 6 * y + y ^ 2) (half true r l)
  let B := subAt 2 (N 1) (N 1 + .var 2) S
  have he : 0 ≤ value (args v a t u 0 0 m n)
      (subAt 3 (N 1 - .var 1 * ((Expr.var 2) ^ 2) * y) (N 1) B) := by
    refine pull hh ?_ ?_ ?_
    · norm_num [value,N]
    · norm_num [value,N,args]; linarith only [ht]
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
  have hf : 0 ≤ value (args v a t Y 0 0 m n) B := by
    refine pull he ?_ ?_ ?_
    · norm_num [value,N]
    · norm_num [value,N,args,y]
      exact hy
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
  have hg : 0 ≤ value (args v a b Y 0 0 m n) S := by
    unfold B at hf
    refine pull hf ?_ ?_ ?_
    · norm_num [value,N,args]
      positivity
    · norm_num [value,N,args]
      exact hb.symm
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
  apply readHalf (hi := true)
  unfold S at hg
  refine pull hg ?_ ?_ ?_
  · norm_num [N,value,y,args]
    change 0 < 1 + 6 * Y + Y ^ 2
    positivity
  · norm_num [value,N,args,y,approx]
    field_simp
    rfl
  · intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
end
end SPR.N9.Fold
