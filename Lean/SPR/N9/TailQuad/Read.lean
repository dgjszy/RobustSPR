import SPR.N9.FreePin.Interval
import SPR.N9.Shift.Chords
import SPR.N9.Ratio.Peel

/-!
# The three contacts and two independent readings on the terminal axis
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.General.RadiusBound
open Terminal.Frame
variable (M : Layout)

theorem order_ab : M.low.t < M.high.t :=
  (M.low.before true true 0 (by decide) (by decide)).trans
    ((M.ok.bands true true false true 0 1 (by decide)).trans
      (M.high.after false true 1 (by decide) (by decide)))

theorem order_by : M.high.t < M.six.t :=
  (M.high.right 3 (by decide) (by decide)).trans (M.six.left 3 (by decide) (by decide))

theorem order_yp : M.six.t < M.seven.t :=
  (M.six.right 7 (by decide) (by decide)).trans (M.seven.left 7 (by decide) (by decide))

theorem order_pq : M.seven.t < M.sevenH.t :=
  (M.seven.before false false 3 (by decide) (by decide)).trans
    ((M.ok.bands false false true true 3 3 (by decide)).trans
      (M.sevenH.after true true 3 (by decide) (by decide)))

def upperSheet := M.D.Q true true

theorem upper_read {u : Bool} (A : Pin M.D 7 u) :
    M.upperSheet.eval A.t = (M.D.P false).eval A.t * (M.D.W false).eval A.t := by
  have h := A.zero false true (by decide) (by decide)
  simp only [upperSheet,Data.Q,Data.W,eval_add,eval_mul,eval_sub] at h ⊢
  linear_combination h

theorem upper_positive {u : Bool} (A : Pin M.D 7 u) : 0 < M.upperSheet.eval A.t := by
  rw [M.upper_read A]
  exact mul_pos (A.sign false) (M.ok.pos false _ A.pos)

theorem upper_chord :
    growth M.seven.t M.sevenH.t M.upperSheet =
      growth M.seven.t M.sevenH.t (M.D.P false) +
      growth M.seven.t M.sevenH.t (M.D.W false) := by
  unfold growth
  rw [M.upper_read M.seven,M.upper_read M.sevenH]
  exact change_mul (M.seven.sign false).ne (M.sevenH.sign false).ne
    (M.ok.pos false _ M.seven.pos).ne' (M.ok.pos false _ M.sevenH.pos).ne'

end
end SPR.N9.FreePin.Layout
