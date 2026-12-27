import SPR.N8.Estimate12.Add

/-!
# Compensating the change of the second weight at the endpoint
-/

namespace SPR.N8.Estimate12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem segment_pos : 0 < R.segment 1 := by
  rw [Frame.segment, one_mul]
  exact mul_pos (div_pos (mul_pos H.np (sub_pos.mpr H.h1)) H.n1') (sub_pos.mpr H.s1)

theorem segment_lt : R.segment 1 < R.h := by
  rw [Frame.segment, one_mul]
  refine (mul_lt_of_lt_one_right
    (div_pos (mul_pos H.np (sub_pos.mpr H.h1)) H.n1') (sub_lt_self _ H.sp)).trans ?_
  rw [div_lt_iff₀ H.n1']
  linarith only [H.hn]

theorem decrease : R.segment 1 < R.segment R.x := by
  rw [Frame.segment, Frame.segment, one_mul]
  refine mul_lt_mul_of_pos ?_ (sub_lt_sub_left (mul_lt_of_lt_one_left H.sp H.x1) 1)
    (div_pos (mul_pos H.np (sub_pos.mpr H.h1)) H.n1') (sub_pos.mpr H.xs)
  rw [div_lt_div_iff₀ H.n1' (sub_pos.mpr H.xn)]
  linarith only [mul_pos H.np (mul_pos (sub_pos.mpr H.hn) H.x1')]

theorem offset :
    R.base.e * ((R.x - R.i) / R.x) - (R.v - R.i) * (1 - R.ξ) / (R.i * (1 - R.v)) < 1 - R.v := by
  have a : (R.x - R.i) / R.x < 1 - R.i := by
    rw [div_lt_iff₀ H.xp]
    linarith only [mul_pos H.ip H.x1']
  have b : R.v - R.i < (R.v - R.i) * (1 - R.ξ) / (R.i * (1 - R.v)) := by
    rw [lt_div_iff₀ (mul_pos H.ip H.v1')]
    exact mul_lt_mul_of_pos_left
      ((mul_lt_of_lt_one_right H.ip (sub_lt_self _ H.vp)).trans
        (sub_pos.mp H.sum_lt)) (sub_pos.mpr H.iv)
  have c := mul_lt_of_lt_one_left (div_pos (sub_pos.mpr H.ix) H.xp) H.e1
  linarith only [a, b, c]

theorem weight_bound :
    (R.x - R.v) * R.base.U - R.weight < R.v * (1 - R.x) * (1 - R.v) := by
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left H.offset (mul_pos H.vp H.x1'))
  have hi := H.ip
  have hv := H.v1'
  have hx := H.xp
  simp only [Frame.weight, Return12.Frame.U, Return12.Frame.r, Return12.Frame.e, Frame.base]
  field_simp
  ring

theorem balance :
    ((R.x - R.v) * R.base.U - R.weight) * R.segment 1 < R.v * (1 - R.x) * (R.τ * (R.h - R.v)) := by
  refine (mul_lt_mul_of_pos_right H.weight_bound H.segment_pos).trans ?_
  rw [mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos H.vp H.x1')
  refine (mul_lt_mul_of_pos_left H.segment_lt H.v1').trans ?_
  refine lt_trans ?_ (lt_mul_of_one_lt_left (sub_pos.mpr H.vh) H.τ1)
  linarith only [mul_pos H.vp (sub_pos.mpr H.h1)]

end Valid

end
end SPR.N8.Estimate12
