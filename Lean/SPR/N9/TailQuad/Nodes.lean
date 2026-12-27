import SPR.N9.TailQuad.Track

/-!
# The first, fourth, fifth and sixth actual rows
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.General.RadiusBound
open Terminal.Frame
variable (M : Layout)

theorem order_za : M.first.t < M.low.t :=
  (M.first.right 2 (by decide) (by decide)).trans (M.low.left 2 (by decide) (by decide))

theorem order_bu : M.high.t < M.four.t :=
  (M.high.right 4 (by decide) (by decide)).trans (M.four.left 4 (by decide) (by decide))

theorem order_uv : M.four.t < M.fourH.t :=
  (M.four.before true false 1 (by decide) (by decide)).trans
    ((M.ok.bands true false false false 1 2 (by decide)).trans
      (M.fourH.after false false 2 (by decide) (by decide)))

theorem order_vx : M.fourH.t < M.five.t :=
  (M.fourH.right 5 (by decide) (by decide)).trans (M.five.left 5 (by decide) (by decide))

theorem order_xy : M.five.t < M.six.t :=
  (M.five.right 6 (by decide) (by decide)).trans (M.six.left 6 (by decide) (by decide))

def nodes : Fin 4 → ℝ := ![M.first.t,M.four.t,M.fourH.t,M.five.t]
def bills : Fin 4 → ℝ[X] := ![M.frontBill,M.jointBill,M.jointBill,M.frontBill]

theorem nodes_order : StrictMono M.nodes := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact M.order_za.trans (M.order_ab.trans M.order_bu)
  · exact M.order_uv
  exact M.order_vx

theorem marked (i : Fin 4) : M.Track (M.bills i) (M.nodes i) := by
  have hy : M.nodes i < M.six.t :=
    (M.nodes_order.monotone (Fin.le_last i)).trans_lt M.order_xy
  have hp := hy.trans M.order_yp
  have ha := M.order_ab.trans M.order_bu
  have hv := M.order_bu.trans M.order_uv
  have hx := hv.trans M.order_vx
  fin_cases i
  · exact M.mark M.remove_front M.first.pos hp M.order_za.ne
      (M.order_za.trans M.order_ab).ne hy.ne (M.first.zero _ _ (by decide) (by decide))
  · exact M.mark M.remove_joint M.four.pos hp ha.ne' M.order_bu.ne'
      hy.ne (M.four.zero _ _ (by decide) (by decide))
  · exact M.mark M.remove_joint M.fourH.pos hp (M.order_ab.trans hv).ne' hv.ne'
      hy.ne (M.fourH.zero _ _ (by decide) (by decide))
  exact M.mark M.remove_front M.five.pos hp (M.order_ab.trans hx).ne' hx.ne'
    hy.ne (M.five.zero _ _ (by decide) (by decide))

end
end SPR.N9.FreePin.Layout
