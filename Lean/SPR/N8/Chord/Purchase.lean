import SPR.N8.Chord.Interpolate

/-!
# Upper price of the switched quartic at Y

Keep the price linear in M, the unknown sum of the first two distances
minus its value when one distance is Y. Both subsequent evaluations
of Q use exactly this bound.
-/

namespace SPR.N8.Back.Expanded

noncomputable section

variable (P : Expanded)

def M := P.total-P.Y-P.prod/P.Y
def factor := (P.L-P.Y)/P.Y/(P.T-P.Y)
def delta := (1-P.Y)*P.factor
def V := (P.Y-P.ell)*P.factor

theorem M_eq : P.M * P.Y = (P.B - P.Y) * (P.Y - P.toLayout.S) := by
  rw [M,sub_mul,div_mul_cancel₀ _ P.Yp.ne']
  unfold total prod
  ring

theorem Mp : 0 < P.M :=
  pos_of_mul_pos_left (P.M_eq.trans_gt (mul_pos (sub_pos.mpr P.YB)
    (sub_pos.mpr P.SY))) P.Yp.le

theorem factorp : 0 < P.factor :=
  div_pos (div_pos (sub_pos.mpr P.YL) P.Yp) (sub_pos.mpr P.YT)

theorem deltap : 0 < P.delta := mul_pos (sub_pos.mpr P.Y1) P.factorp

theorem factor_eq : P.factor * P.Y * (P.T - P.Y) = P.L - P.Y := by
  unfold factor
  rw [mul_right_comm,div_mul_cancel₀ _ (sub_pos.mpr P.YT).ne',div_mul_cancel₀ _ P.Yp.ne']

private theorem fee_lt (hs : P.switched = true) :
    (P.A - P.Y) * P.bar (-P.Y) 1 * (P.Y - P.H) <
      (P.T - P.Y) * (P.Y - P.X) ^ 2 * (P.Y - P.ell) * (1 - P.Y) := by
  have h := P.feeY hs
  have h₁ := mul_lt_mul_of_pos_right h (sub_pos.mpr (P.HY hs))
  apply h₁.trans
  have h₂ := mul_lt_mul_of_pos_left (P.interpolate hs) (sub_pos.mpr (P.HY hs))
  have h₃ := mul_lt_mul_of_pos_right (sub_lt_sub_left P.XH P.Y)
    (mul_pos (sub_pos.mpr P.XY) (sub_pos.mpr (P.ellY hs)))
  have h₄ := mul_lt_mul_of_pos_left (h₂.trans h₃)
    (mul_pos (sub_pos.mpr P.YT) (sub_pos.mpr P.Y1))
  linarith only [h₄]

/-- The value at Y must fit inside the price budget. -/
theorem purchase (F : P.Sheets) (hs : P.switched = true) :
    F.poly P.Y < P.Y ^ 2 * P.M * (1 - P.Y) * P.V := by
  have h := mul_pos (sq_pos_of_pos (sub_pos.mpr P.YT)) (sq_pos_of_pos (sub_pos.mpr P.XY))
  apply lt_of_mul_lt_mul_left _ h.le
  rw [F.switched hs]
  have hw := mul_pos (mul_pos (sub_pos.mpr P.YB) (sub_pos.mpr P.SY)) (sub_pos.mpr P.YL)
  apply lt_of_eq_of_lt _ ((mul_lt_mul_of_pos_right (P.fee_lt hs) hw).trans_eq _)
  · ring
  · rw [← P.M_eq,← P.factor_eq,V]
    ring

end
end SPR.N8.Back.Expanded
