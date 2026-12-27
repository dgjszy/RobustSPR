import SPR.N8.Stack.Peak
import SPR.N8.Stack.Table

/-!
# The four-parameter obstruction
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

theorem rejected {F : Scale} (hf : Screen F) (i : ℕ) (b : Cell)
    (h : In (coordinates F) b) : ok i b = false := by
  unfold ok
  cases he : valid b with
  | false => rfl
  | true =>
    simp only [valid,decide_eq_true_eq] at he
    obtain ⟨p₀,p₁,p₂,p₃⟩ := he
    have ht : Inside F b := by
      refine ⟨hf,h,?_⟩
      intro j hj
      interval_cases j <;> assumption
    rw [Bool.true_and]
    match i with
    | 4 => exact ht.start
    | 5 => exact ht.order
    | 6 => exact ht.span
    | 7 => exact ht.positive
    | 8 => exact ht.sum
    | 9 => exact ht.test ht.highA
    | 10 => exact ht.width_ok ht.highI
    | 11 => exact ht.peak_ok
    | 0 | 1 | 2 | 3 | _+12 => rfl

theorem start {F : Scale} (hf : Screen F) : In (coordinates F) initial := by
  have unit {x : ℝ} (hx : 0 < x) (ht : x < 1) : Span.Has ⟨0,1,1⟩ x :=
    ⟨⟨hx.le,by simp [Span.lo,hx.le]⟩,⟨hx.le,by simp [Span.hi,ht.le]⟩⟩
  intro i
  match i with
  | 0 =>
    refine ⟨⟨F.ap.le,?_⟩,⟨F.ap.le,?_⟩⟩
    · norm_num [coordinates,initial,Span.lo]
      linarith only [hf.first]
    · norm_num [coordinates,initial,Span.hi]
      linarith only [F.at']
  | 1 => exact unit F.kp F.kt
  | 2 => exact unit F.sp F.st
  | _+3 => exact unit F.dp hf.small

/-- The derived real inequalities are jointly inconsistent. -/
theorem close (F : Scale) (hf : Screen F) : False := tree _ (rejected hf) (start hf)

end Test

end
end SPR.N8.Stack
