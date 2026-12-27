import SPR.N8.Horizontal.LeftTest
import SPR.N8.Horizontal.RightTest
import SPR.N8.Horizontal.Half
import SPR.N8.Horizontal.Table

/-!
# Eliminating the two-window readings

Each of the seven labels has its own soundness theorem. The split tree
sees only the five real coordinates of the scale.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test


theorem rejected (F : Scale) (hc : F.square (F.k + F.s) 1 ≤
    F.ceiling (F.k + F.s) 1 + F.bill (F.k + F.s) 1) (i : ℕ) (b : Cell) (h : In (coordinates F) b) :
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
    | 8 => exact ht.mid_ok hc
    | 9 => exact ht.right_ok
    | 10 => exact ht.left_ok false
    | 11 => exact ht.left_ok true
    | 0 | 1 | 2 | 3 | 4 | _+12 => rfl

theorem start (F : Scale) : In (coordinates F) initial := by
  have unit {x : ℝ} (hx : 0 < x) (ht : x < 1) : Span.Has ⟨0,1,1⟩ x :=
    ⟨⟨hx.le,by simp [Span.lo,hx.le]⟩,⟨hx.le,by simp [Span.hi,ht.le]⟩⟩
  intro i
  match i with
  | 0 => exact unit F.ap F.at'
  | 1 => exact unit F.ep F.et
  | 2 =>
    refine ⟨⟨F.kp.le,?_⟩,⟨F.kp.le,?_⟩⟩
    · simp [coordinates,initial,Span.lo,F.kp.le]
    · simpa [coordinates,initial,Span.hi] using F.kt.le
  | 3 => exact unit F.wp F.wt
  | _+4 => exact unit F.tp F.tt

/-- No set of two-window readings satisfies the derived conditions. -/
theorem close (F : Readings) : False := by
  exact tree _ (rejected F.scale F.middle) (start F.scale)

end Test

end
end SPR.N8.Horizontal
