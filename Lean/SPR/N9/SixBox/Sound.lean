import SPR.N9.SixBox.Line
import SPR.N9.SixBox.Pass

/-!
# Every witness survives a contraction and at least one child
-/
namespace SPR.N9.SixBox
noncomputable section

namespace Fits
variable {P : Point} {b : Cell} (h : Fits P b) (w : P.Tests)
include h w

theorem narrow : Fits P b.narrow :=
  ⟨h.height w,h.d.best (h.need w),h.upper w,h.l,h.B w,h.t,h.T,h.a,h.c,h.x,h.top w,h.cu⟩

theorem step : Fits P b.step := h.order.narrow w

theorem survives (n : ℕ) : Cell.scan n b = false := by
  induction n generalizing b with
  | zero => exact h.alive
  | succ n ih =>
    have he := h.step w
    have hf := he.step w
    simp only [Cell.scan,he.alive,hf.alive,Bool.false_eq_true,if_false]
    rcases hf.branch with a|a
    · simp only [ih a,Bool.false_and]
    simp only [ih a,Bool.and_false]
end Fits

/-- The lower and upper tests cannot coexist on any real positions. -/
theorem impossible {P : Point} (w : P.Tests) : False :=
  Bool.noConfusion (pass.symm.trans ((Fits.root P).survives w 17))

end
end SPR.N9.SixBox
