import SPR.N9.Slant.Width

/-!
# Two genuine values and one strict late value for the quartic
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Axis

variable {B : Data} (F : Axis B)


theorem readV : B.D.eval B.v = F.I.ω * (B.v * F.ξ * B.V B.v) := by
  rw [F.I.gap]
  simp [Layout.U,ξ]

theorem scale (z : ℝ) : F.point z = B.v * (1 + F.t * z) := by
  have := B.vpos
  unfold point t
  field_simp

theorem read (z : ℝ) :
    B.D.eval B.v * F.D z = B.D.eval B.v * ((1 + F.t * z) * (1 + z) * F.V z) -
      F.I.ω * F.I.ζ * (F.point z + F.I.ρ) * (F.point z - F.I.Ω) * B.U (F.point z) := by
  rw [← F.dp,F.I.gap (F.point z),F.node,F.vShift,F.readV,F.scale]
  ring

theorem earlyV : F.V (-F.h) = big F.h F.n F.x := by unfold V big; ring

theorem earlyD : F.D (-F.h) = (1 - F.t * F.h) * (1 - F.h) * big F.h F.n F.x := by
  have hh := F.read (-F.h)
  rw [F.leftNode,F.earlyV,show B.U B.u = 0 by simp [Layout.U]] at hh
  apply mul_left_cancel₀ (B.dw.pos _ B.vpos).ne'
  linarith only [hh]

theorem lateD : F.D (1 / F.w) < (1 + F.t * (1 / F.w)) * (1 + 1 / F.w) * F.V (1 / F.w) := by
  have hh := F.read (1 / F.w)
  rw [F.rightNode] at hh
  have hl := mul_pos (sub_pos.mpr (B.uv.trans B.vl)) (sub_pos.mpr B.vl)
  have hr := mul_pos (mul_pos F.I.wp F.I.zp) (add_pos B.lpos F.I.rp)
  have hp := mul_pos (mul_pos hr (sub_pos.mpr F.I.ol)) hl
  apply lt_of_mul_lt_mul_left _ (B.dw.pos _ B.vpos).le
  unfold Layout.U at hh
  linarith only [hh,hp]

end Axis

end
end SPR.N9.Slant

