import SPR.N9.SecondBill.Interpret

/-!
# Keep a chosen portion of the positive factors in a coefficient check
-/
namespace SPR.N9.SecondBill
noncomputable section

open SPR.N8.Certificate SPR.N6.Tail.ExprValue Cross.Cone

namespace Pack

def guarded (s : Bool) (w : Weight) :=
  Radix.check 5 (w.code * (atChart true true s).core)

theorem retain {s : Bool} {w : Weight} (h : guarded s w = true) :
    Radial.cone (formula true true s) s := by
  intro D x t R y hd hx ht hr hy
  let X := Radial.args D x t R y
  have hn : ∀ i, 0 ≤ X i := Radial.inputs hd hx ht hr hy
  have hh : 0 ≤ value X w.code * value X (atChart true true s).core :=
    Radix.sound h X hn
  rw [Weight.numeric] at hh
  rw [← chart]
  exact mul_nonneg (Weight.pos X _ hn).le
    (nonneg_of_mul_nonneg_right hh (Weight.pos X w hn))

end Pack
end
end SPR.N9.SecondBill
