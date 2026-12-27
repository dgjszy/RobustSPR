import SPR.N8.ShiftLong11.Span

/-!
# The long polynomial factors and the scaled distances
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

def wideX := (1 - R.U₀ * R.w) * R.δ * R.C * R.C * ((R.n + R.m) ^ 2 - R.m) * R.wideZ

def wideY := 13 * R.n * (R.n * (R.n + R.m) + R.m) * (R.C + R.m) * (R.C + R.w * R.m) * R.E

def wideV := 16 * (R.C + R.m) * (R.C + R.w * R.m) + R.v * R.w * R.wideZ

end Frame

namespace Tilt

variable {R : Frame} (D : Tilt R)
include D

theorem cw_pos : 0 < R.C + R.w * R.m :=
  add_pos D.H.Cp (mul_pos D.H.wp D.H.mp)

theorem wideY_pos : 0 < R.wideY := by
  have hn := D.H.np
  have hm := D.H.mp
  have hw := D.H.wp
  have he := D.H.Ep
  have hc := D.H.Cp
  unfold Frame.wideY
  positivity

theorem wideV_pos : 0 < R.wideV :=
  add_pos (mul_pos (mul_pos (by norm_num) (add_pos D.H.Cp D.H.mp)) D.cw_pos)
    (mul_pos (mul_pos D.H.vp D.H.wp) D.wideZ_pos)

theorem distance : R.w * (R.Q + R.E) = R.C + R.w * R.m := by
  rw [← R.E_eq, ← add_assoc, mul_add, D.H.Cw]

theorem q_distance : R.w * (R.q - R.v) = R.C + R.w * R.m := by
  rw [← D.distance]
  unfold Frame.Q Frame.E
  ring

theorem fraction_Q :
    R.Q / (R.Q + R.E) = (1 - R.U₀ * R.w) * R.C / (R.C + R.w * R.m) := by
  rw [div_eq_div_iff (add_pos D.H.Qp D.H.Ep).ne' D.cw_pos.ne', ← D.distance, ← D.H.Cw]
  linarith only [congrArg (· * R.w * (R.Q + R.E)) D.H.UQ]

end Tilt

end
end SPR.N8.Tail33
