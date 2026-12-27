import SPR.N9.Revisit.Rates

/-!
# Evaluate the same two corners on the fourth and sixth bands
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

abbrev W (axis : Bool) (x : ℝ) := (C.D.W axis).eval (x+C.zero)

theorem Wpos (e : Bool) {x : ℝ} (hx : 0 < x) : 0 < C.W e x :=
  C.ok.pos e _ (add_pos hx C.pos)

theorem up_four :
    (C.sheet false true).eval C.v = C.Xw.eval C.v * C.W true C.v ∧
    (C.sheet true false).eval C.v = C.Vw.eval C.v * C.W false C.v ∧
    C.Vw.eval C.v * (C.H false).eval C.v = -(C.Xw.eval C.v * (C.F false).eval C.v) := by
  have hz := C.fourH.zero false false (by decide) (by decide)
  simp only [sheet,Xw,Vw,W,H,F,taylor_eval,v,sub_add_cancel,Data.W,Data.Q,eval_add,eval_mul,
    eval_sub] at hz ⊢
  refine ⟨?_,?_,?_⟩ <;> linarith only [hz]

theorem up_six :
    (C.sheet false true).eval C.y = -C.Vw.eval C.y * C.W false C.y ∧
    (C.sheet true false).eval C.y = -C.Xw.eval C.y * C.W true C.y ∧
    C.Xw.eval C.y * (C.F true).eval C.y = -(C.Vw.eval C.y * (C.H true).eval C.y) := by
  have hz := C.six.zero true true (by decide) (by decide)
  simp only [sheet,Xw,Vw,W,H,F,taylor_eval,y,sub_add_cancel,Data.W,Data.Q,eval_add,eval_mul,
    eval_sub] at hz ⊢
  refine ⟨?_,?_,?_⟩ <;> linarith only [hz]

theorem Xpos : 0 < C.Xw.eval C.v := by
  rw [Xw,taylor_eval,v,sub_add_cancel]
  exact C.fourH.sign true

theorem Vneg : C.Vw.eval C.y < 0 := by
  rw [Vw,taylor_eval,y,sub_add_cancel]
  exact C.six.sign false

end Layout

end
end SPR.N9.Relocate
