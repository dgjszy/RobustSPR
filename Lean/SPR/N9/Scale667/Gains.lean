import SPR.N9.Scale667.Flow

/-!
# Two positive normalized bounds used in the compact exclusion
-/
namespace SPR.N9.LastSeven.Panel
noncomputable section

variable (D : Panel)

theorem paid_norm : (1-D.s)*D.A < D.U := by
  have he := (mul_pos D.wp D.rate_pos).trans D.pay
  apply lt_of_mul_lt_mul_left _ D.dp.le
  rw [mul_left_comm,D.dA,D.dU]
  exact sub_pos.mp he

theorem gain_norm :
    D.A-D.B < D.flow*D.surge*(D.U-(1-D.s)*D.A) := by
  apply lt_of_mul_lt_mul_left _ D.dp.le
  rw [mul_sub,D.dA,D.dB,mul_left_comm,mul_sub,D.dU,mul_left_comm,D.dA]
  exact D.gain_left

theorem gain_aux : D.A-D.B < D.flow*D.surge*D.U*D.rate := by
  apply lt_of_mul_lt_mul_left _ D.dp.le
  rw [mul_sub,D.dA,D.dB,← mul_assoc,mul_left_comm D.d,D.dU]
  exact D.gain

theorem gain_last :
    (D.A-D.B)*(D.V+D.n*D.B)*D.Y < D.B*D.flow*(D.n*D.U*D.surge)*(D.Y+D.n*D.A) := by
  have hp := mul_pos (mul_pos D.flow_pos D.surge_pos) D.Up
  have he := D.gain_aux.trans_le (mul_le_mul_of_nonneg_left D.rate_cap hp.le)
  have hy := D.Yp
  have hv := add_pos D.Vp (mul_pos D.np D.Bp)
  rw [mul_comm D.n D.B] at hv
  field_simp at he
  convert he using 1 <;> ring

end
end SPR.N9.LastSeven.Panel
