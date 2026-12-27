import SPR.N8.Vertical.Choices
import SPR.N8.Vertical.RightTest
import SPR.N8.Vertical.Half
import SPR.N8.Vertical.Imag
import SPR.N8.Vertical.Table

/-!
# Eliminating the two-window readings

Each of the eight labels has its own soundness theorem. The split tree
sees only the five real coordinates of the scale.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Certificate.Grid

open Horizontal.Test

namespace Test


theorem rejected (F : Full) (i : ℕ) (b : Cell) (h : In (coordinates F) b) :
    ok i b = false := by
  unfold ok
  cases he : valid b with
  | false => rfl
  | true =>
    simp only [valid,decide_eq_true_eq,positive] at he
    obtain ⟨⟨⟨⟨p₀,p₁⟩,p₂⟩,p₃⟩,p₄⟩ := he
    have ht : Inside F b := by
      refine ⟨h,?_⟩
      intro j hj
      interval_cases j <;> assumption
    rw [Bool.true_and]
    match i with
    | 5 => exact ht.k_ok
    | 6 => exact ht.pay_ok
    | 7 => exact ht.half_ok
    | 8 => exact ht.imag_ok
    | 9 => exact ht.right_ok
    | 10 => exact ht.adaptive_ok false
    | 11 => exact ht.adaptive_ok true
    | 12 => exact ht.fixed_ok
    | 0 | 1 | 2 | 3 | 4 | _+13 => rfl

theorem start (F : Full) : In (coordinates F) initial := by
  have unit {x : ℝ} (hx : 0 < x) (ht : x < 1) : Span.Has ⟨0,1,1⟩ x :=
    ⟨⟨hx.le,by simp [Span.lo,hx.le]⟩,⟨hx.le,by simp [Span.hi,ht.le]⟩⟩
  intro i
  match i with
  | 0 => exact unit F.ap F.at'
  | 1 =>
    refine ⟨⟨F.ep.le,?_⟩,⟨F.ep.le,?_⟩⟩
    · simp [coordinates,initial,Span.lo,F.ep.le]
    · norm_num [coordinates,initial,Span.hi]
      linarith only [F.es]
  | 2 =>
    refine ⟨⟨F.kp.le,?_⟩,⟨F.kp.le,?_⟩⟩
    · simp [coordinates,initial,Span.lo,F.kp.le]
    · simpa [coordinates,initial,Span.hi] using F.kt.le
  | 3 => exact unit F.wp F.wt
  | _+4 => exact unit F.tp F.tt

/-- No set of two-window readings satisfies the derived conditions. -/
theorem close (F : Full) : False := tree _ (rejected F) (start F)

end Test

end
end SPR.N8.Vertical

