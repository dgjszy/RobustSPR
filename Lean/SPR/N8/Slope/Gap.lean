import SPR.N8.Slope.Shift
import SPR.N8.Slope.Width

/-!
# Two exact readings of the common gap and a strict terminal reading
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Five

namespace Axis

variable {B : Data} (F : Axis B)

theorem readV : B.D.eval B.v = F.I.ω * (F.ξ * B.V B.v) := by
  rw [F.I.gap]
  simp [Layout.U,ξ]

theorem read (z : ℝ) :
    B.D.eval B.v * F.D z = B.D.eval B.v * ((1 + z) * F.V z) -
      F.I.ω * F.I.ζ * (F.point z - F.I.Ω) * B.U (F.point z) := by
  rw [← F.dp,← point,F.I.gap (F.point z),F.node,F.vShift,F.readV]
  ring

theorem earlyV : F.V (-F.h) = big F.h F.n F.x := by unfold V big; ring

theorem earlyD : F.D (-F.h) = (1 - F.h) * big F.h F.n F.x := by
  have hh := F.read (-F.h)
  rw [F.leftNode,F.earlyV,show B.U B.u = 0 by simp [Layout.U]] at hh
  apply mul_left_cancel₀ (B.dw.pos _ B.vpos).ne'
  linarith only [hh]

theorem lateD : F.D (1 / F.w) < (1 + 1 / F.w) * F.V (1 / F.w) := by
  have hh := F.read (1/F.w)
  rw [F.rightNode] at hh
  have hl := mul_pos (sub_pos.mpr (B.uv.trans B.vl)) (sub_pos.mpr B.vl)
  have hp := mul_pos (mul_pos (mul_pos F.I.wp F.I.zp) (sub_pos.mpr (F.I.op.trans B.pl))) hl
  apply lt_of_mul_lt_mul_left _ (B.dw.pos _ B.vpos).le
  unfold Layout.U at hh
  linarith only [hh,hp]

end Axis

end
end SPR.N8.Slope
