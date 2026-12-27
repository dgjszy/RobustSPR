import SPR.N5.FixedFirst.Shape

/-!
# Two upper bounds on the high - frequency cost

The two estimates use separate parts of the odd width. Their minimum is
important when the shared interface coefficient has a large range.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

def gainSum := K.R + K.y
def excess := 2 * K.Y + K.Z
def headCost := (K.m - K.j * K.x) * (1 - K.τ) + K.x * (K.y - K.δ)
def tailCost := K.b * (K.q - K.z + K.w)

theorem sum_pos : 0 < K.gainSum := add_pos_of_pos_of_nonneg K.R_pos K.hy
theorem excess_pos : 0 ≤ K.excess := by unfold excess; linarith only [K.hY, K.hZ]

theorem ax_z : K.A * K.x ≤ K.z := by linarith only [K.room, K.pl, K.ha]
theorem au_z : K.A * K.u ≤ K.z := by
  unfold u
  linarith only [K.ax_z, K.Ap]

theorem head_le :
    K.headCost ≤ K.z * (1 + 2 * K.y + K.A * K.excess) := by
  have hn : 0 ≤ K.m - K.j * K.x := by
    have h : K.m - K.j * K.x = K.L + K.L * K.Z + (K.x + 1) * K.y := by
      have hv := K.ZL
      unfold L at hv ⊢
      unfold y
      linarith only [hv]
    rw [h]
    exact add_nonneg (add_nonneg K.hL.le (mul_nonneg K.hL.le K.hZ))
      (mul_nonneg (add_pos K.xp zero_lt_one).le K.hy)
  have hh : K.L + K.L * K.Z + (2 * K.x + 1) * K.y ≤ K.z * (1 + 2 * K.y + K.A * K.excess) := by
    have he := mul_le_mul_of_nonneg_right K.ha (mul_nonneg K.zp.le K.excess_pos)
    have hL : K.L ≤ K.z := sub_le_self _ zero_le_one
    unfold excess at he ⊢
    linarith only [he, hL, K.YL, K.hy, mul_le_mul_of_nonneg_right hL K.hY,
      mul_le_mul_of_nonneg_right hL K.hZ, mul_le_mul_of_nonneg_right K.xz.le K.hy]
  have hz := K.ZL
  unfold headCost
  apply le_trans _ hh
  have h := mul_nonneg K.wt.le hn
  unfold L at hz ⊢
  unfold y
  linarith only [h, hz, mul_nonneg K.xp.le K.dh]

theorem tail_eq : K.tailCost =
    K.x - K.p + K.L * K.excess + K.y * (K.L - K.w) - K.A * K.J * (K.v - K.w) := by
  have hz := K.ZL
  have hy := K.YL
  unfold tailCost excess y L w v
  unfold y L at hy
  unfold L at hz
  have hm := K.m_eq
  unfold j at hy hz ⊢
  linarith only [hz, hy, hm]

theorem vw : K.w ≤ K.v := by
  linarith only [K.uv, K.C_eq, K.C_lt]

theorem tail_small : K.tailCost ≤ K.x + K.z * K.excess + K.y * K.z := by
  rw [K.tail_eq]
  have hl : K.L ≤ K.z := sub_le_self _ zero_le_one
  linarith only [K.hp, mul_le_mul_of_nonneg_right hl K.excess_pos,
    mul_le_mul_of_nonneg_left hl K.hy, mul_nonneg K.hy K.hw.le,
    mul_nonneg (mul_nonneg K.Ap.le K.gain) (sub_nonneg.mpr K.vw)]

theorem tail_large : K.tailCost ≤ K.x + K.z * K.excess + K.z + (K.y - 1) * K.u := by
  rw [K.tail_eq]
  have hl : K.L ≤ K.z := sub_le_self _ zero_le_one
  have h := mul_le_mul_of_nonneg_right K.y_le (sub_nonneg.mpr K.vw)
  linarith only [K.hp, h, mul_le_mul_of_nonneg_right hl K.excess_pos,
    hl, K.hw, K.uv, congrArg (fun a : ℝ ↦ K.y * a) K.uv]

end
end SPR.N5.FixedFirst.Frame
