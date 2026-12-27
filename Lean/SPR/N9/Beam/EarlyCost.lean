import SPR.N9.Beam.EarlyLimit
import SPR.N9.Beam.Demand

/-!
# Two lower bounds for the gain term from the actual upper odd root
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


theorem IπZ : P.t * (2 - P.t) < P.I P.L.π * P.Z := by
  have hd := mul_lt_mul_of_pos_right P.Δlimit (sub_pos.mpr P.t1)
  have h : (1 + P.t) * (1 - P.t) = P.Z := by linarith only [P.t₂]
  rw [mul_right_comm,h,Δ,mul_sub,mul_comm P.Z,P.Ic] at hd
  linarith only [hd]

theorem early_cost : 2 * P.t - 1 < P.t * (2 - P.t) * P.q := by
  have h := mul_lt_mul_of_pos_right P.IπZ (sub_pos.mpr P.q1)
  linarith only [h,mul_lt_mul_of_pos_right P.Iπ P.Zp,P.t₂]

theorem early_cost' : 2 * P.t ^ 2 - 1 < P.t ^ 2 * P.q := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2 - P.t by linarith only [P.t1])
  linarith only [mul_lt_mul_of_pos_left P.early_cost P.tp,
    mul_pos (pow_pos (sub_pos.mpr P.t1) 2) (add_pos one_pos P.tp)]

end View

end
end SPR.N9.Beam

