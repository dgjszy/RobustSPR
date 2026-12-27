import SPR.N8.Exposure33.First

/-!
# The distance left at the last lower odd root
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem π_budget :
    (B.Y - B.π) * ((B.c - B.z) * (B.η - B.z)) <
      (B.r - B.z) * (B.s - B.z) * (B.Y - B.z - B.shift) := by
  apply lt_trans _ (H.move_first H.zπ H.pi.le)
  have h₀ := (one_lt_div (H.W_pos H.pi.le)).mpr H.gain_pi
  exact mul_lt_mul_of_pos_right (lt_mul_of_one_lt_left
    (sub_pos.mpr (H.pi.trans H.iY)) h₀)
    (mul_pos (sub_pos.mpr H.zc) (sub_pos.mpr H.zη))

theorem i_gap : B.i - B.π + B.shift < B.Y - B.π := by
  linarith only [H.ik_shift, H.kY]

theorem first_fraction : (B.Y - B.z - B.shift) * (B.i - B.π + B.shift) < B.i * (B.Y - B.π) := by
  have hp : 0 < B.π - B.shift := by
    unfold Frame.shift
    linarith only [H.xp, H.ηp]
  linarith only [mul_pos hp (sub_pos.mpr H.i_gap),
    mul_nonneg H.z0 (add_pos (sub_pos.mpr H.pi) H.shift_pos).le]

theorem distance_gap : B.ρ * B.π < B.gap * (B.n - B.i) := by
  have h := H.debit_pos
  unfold Frame.debit Frame.prod at h
  linarith only [h, mul_pos H.gap_pos (sub_pos.mpr H.gn)]

theorem distance_price :
    B.ρ * B.i < (B.i - B.π + B.shift) * (B.n - B.π - B.shift) := by
  have ha : B.shift < B.n - B.i := by linarith only [H.ik_shift, H.kn]
  have hh := H.distance_gap
  unfold Frame.gap at hh
  linarith only [hh, mul_pos H.shift_pos (sub_pos.mpr ha),
    mul_pos (sub_pos.mpr H.pi) (sub_pos.mpr H.sum_lt),
    mul_pos H.ρp (sub_pos.mpr H.in')]

theorem distance_raw :
    (B.c - B.z) * (B.η - B.z) * B.ρ <
      (B.r - B.z) * (B.s - B.z) * (B.n - B.π - B.shift) := by
  have hp := add_pos (sub_pos.mpr H.pi) H.shift_pos
  have hy := sub_pos.mpr (H.pi.trans H.iY)
  have hh := mul_pos (sub_pos.mpr H.zr) (sub_pos.mpr H.zs)
  have ha := mul_lt_mul_of_pos_right H.π_budget hp
  have hb := mul_lt_mul_of_pos_left H.first_fraction hh
  have hc : (B.c - B.z) * (B.η - B.z) * (B.i - B.π + B.shift) <
      (B.r - B.z) * (B.s - B.z) * B.i := by
    apply lt_of_mul_lt_mul_left _ hy.le
    linarith only [ha, hb]
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [mul_lt_mul_of_pos_right hc H.ρp, mul_lt_mul_of_pos_left H.distance_price hh]

/-- This estimate retains a nonzero first contact. -/
theorem distance : B.c * (B.ξ - B.z) < B.s * (B.n - B.π) := by
  have ha : B.c * (B.r - B.z) < B.ρ * (B.c - B.z) := by
    linarith only [mul_pos H.cpos (sub_pos.mpr (H.ra.trans H.ar)),
      mul_nonneg H.z0 (sub_pos.mpr H.rc).le]
  have hb : 0 < B.n - B.π - B.shift := by linarith only [H.ik_shift, H.kn, H.pi]
  have hc := mul_lt_mul_of_pos_right ha (sub_pos.mpr H.zη)
  have hd : B.c * (B.η - B.z) < (B.s - B.z) * (B.n - B.π - B.shift) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr H.zr).le
    linarith only [hc, H.distance_raw]
  have he := mul_pos (sub_pos.mpr H.cs) H.shift_pos
  have hf := mul_nonneg H.z0 hb.le
  unfold Frame.shift at hd he hf
  linarith only [hd, he, hf]

end Valid

end
end SPR.N8.Data33
