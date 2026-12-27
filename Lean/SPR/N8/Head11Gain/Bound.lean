import SPR.N8.Head11Gain.Order

/-!
# The bound on the second true even root from the two readings
-/

namespace SPR.N8.Head11Gain

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem pair_bound :
    (R.π - R.c) * (1 - R.z) * (1 - R.a) * R.b < (R.c - R.a) * (R.b - R.z) * (R.π - R.b) := by
  have h := H.angle
  rw [Frame.J, Frame.J, div_lt_div_iff₀ (mul_pos H.bpos (sub_pos.mpr H.bc))
    (mul_pos H.ap (sub_pos.mpr H.ac))] at h
  unfold Frame.r at h
  apply lt_of_mul_lt_mul_left _ (mul_pos H.ap (sub_pos.mpr H.ab)).le
  linarith only [h]

theorem zb : R.z < R.b := by
  have h := mul_pos (mul_pos (mul_pos (sub_pos.mpr H.cπ) (sub_pos.mpr H.z1))
    (sub_pos.mpr H.a1)) H.bpos
  exact sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_left (h.trans H.pair_bound)
    (sub_pos.mpr H.bπ).le) (sub_pos.mpr H.ac).le)

theorem zc : R.z < R.c := H.zb.trans H.bc
theorem rate_one : R.rate < 1 := (div_lt_one H.cp).mpr H.zc

theorem price_π :
    R.π * (R.b * (1 - R.c) + R.z * (R.c - R.b)) < R.b * R.c * (1 - R.b) := by
  have h : R.c - R.a < R.c * (1 - R.a) := by linarith only [mul_pos H.ap (sub_pos.mpr H.c1)]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr H.a1).le
  linarith only [H.pair_bound, mul_lt_mul_of_pos_right h
    (mul_pos (sub_pos.mpr H.zb) (sub_pos.mpr H.bπ))]

theorem rate_π : R.rate * R.π < R.b := by
  have h := H.price_π
  rw [Frame.rate, div_mul_eq_mul_div, div_lt_iff₀ H.cp]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr H.b1).le
  linarith only [h, mul_pos H.πp (mul_pos (sub_pos.mpr H.zb) (sub_pos.mpr H.c1))]

/-- An upper bound for the amount by which π can exceed c. -/
theorem spread :
    R.b * (R.π - R.c) * (1 - R.b) < R.π * (R.c - R.b) * (R.b - R.z) := by
  linarith only [H.price_π]

end Valid

end
end SPR.N8.Head11Gain
