import SPR.N8.ShiftLong11.Span

/-!
# Eliminating the physical lower contact d
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem vj : R.v < R.j := H.v1.trans H.j1

theorem pole_ratio {t : ℝ} (ht : t < R.h) (hj : t < R.j) :
    R.N / R.O * R.line t * (R.h - t) * R.poleRatio t = R.h * R.Y * (R.d - t) / R.d := by
  have hl := H.lp
  have hn := H.Np
  have hd := H.dp
  have ho := H.Op
  have hp := H.jpos
  have ha := sub_pos.mpr ht
  have hb := sub_pos.mpr hj
  have hc := sub_pos.mpr (hj.trans H.jl)
  unfold Frame.line Frame.poleRatio
  field_simp

theorem balance :
    R.m * R.β * R.h * R.Y =
      (R.β * (R.N / R.O * R.line R.v)) * (R.h - R.v) * R.poleRatio R.v +
      R.v * ((R.β * (R.N / R.O * (-R.line 1))) * (R.h - 1) * R.poleRatio 1) := by
  have h₁ := H.pole_ratio H.vh H.vj
  have h₂ := H.pole_ratio H.h1 H.j1
  have h₃ : R.h * R.Y * (R.d - R.v) / R.d - R.v * (R.h * R.Y * (R.d - 1) / R.d) =
    R.m * R.h * R.Y := by
    have hd := H.dp
    unfold Frame.m
    field_simp
    ring
  rw [← h₁, ← h₂] at h₃
  linarith only [congrArg (R.β * ·) h₃]

end Valid

end
end SPR.N8.Tail33
