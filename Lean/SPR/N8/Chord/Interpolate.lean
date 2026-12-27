import SPR.N8.Chord.Ratio

/-!
# Price interpolation for a change of corner

Use one and the same I,K in the two estimates. After multiplication by K,
the upper endpoint in the linear interpolation is a sum of a square
and two products with known signs.
-/

namespace SPR.N8.Back.Expanded

noncomputable section

variable (P : Expanded)

theorem XY : P.X < P.Y := P.XK.trans P.KY
theorem YT : P.Y < P.T := P.Y1.trans (P.oneA.trans P.AT)
theorem YB : P.Y < P.B := P.YT.trans P.TB
theorem SY : P.toLayout.S < P.Y := P.SX.trans P.XY

private theorem endpoint (hs : P.switched = true) :
    0 < P.K * P.Y * (P.K - P.X) + P.X * P.Y * (P.Y - P.K) - P.K * (P.Y - P.X) * P.W := by
  let a := Real.sqrt (P.X*P.Y)
  have h : a^2 = P.X*P.Y := Real.sq_sqrt P.xy.le
  have ha : 0 < a := Real.sqrt_pos.mpr P.xy
  have ax : P.X < a := by
    apply lt_of_pow_lt_pow_left₀ 2 ha.le
    rw [h,pow_two]
    exact mul_lt_mul_of_pos_left P.XY P.Xp
  have ay : a < P.Y := by
    apply lt_of_pow_lt_pow_left₀ 2 P.Yp.le
    rw [h,pow_two]
    exact mul_lt_mul_of_pos_right P.XY P.Yp
  have aw : P.W < a := lt_of_pow_lt_pow_left₀ 2 ha.le ((P.WXY hs).trans_eq h.symm)
  have h₁ := mul_nonneg P.Yp.le (sq_nonneg (P.K-a))
  have h₂ := mul_pos (mul_pos P.Kp (sub_pos.mpr ay)) (sub_pos.mpr ax)
  have h₃ := mul_pos (mul_pos P.Kp (sub_pos.mpr P.XY)) (sub_pos.mpr aw)
  linarith only [h₁,h₂,h₃,congrArg ((P.Y-P.K)*·) h]

/-- Comparison of the two remaining linear factors at the fifth contact. -/
theorem interpolate (hs : P.switched = true) :
    (P.Y - P.I) * (P.Y - P.K) < (P.Y - P.X) * (P.Y - P.ell) := by
  have he : P.p*P.ell = P.D*P.W := mul_div_cancel₀ _ P.pp.ne'
  have hk := P.FK
  rw [← P.Dxy] at hk
  have h₀ := mul_pos (mul_pos P.Kp P.Yp) (sub_pos.mpr P.XK)
  have h₁ := mul_pos (sub_pos.mpr P.D_lt) h₀
  have h₂ := mul_pos P.Dp (P.endpoint hs)
  have h₃ := mul_lt_mul_of_pos_right hk (sub_pos.mpr P.KY)
  apply lt_of_mul_lt_mul_left _ (mul_pos P.pp P.Kp).le
  linarith only [h₁,h₂,h₃,congrArg ((P.K*(P.Y-P.X))*·) he]

end
end SPR.N8.Back.Expanded
