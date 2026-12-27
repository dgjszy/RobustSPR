import SPR.N5.Saturation.Prices

/-!
# Upper estimates for the required zero of the odd numerator

When A exceeds a, the interval of admissible zeros is bounded above.
These two affine comparisons account for the changeover at y = 1.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

def gapA := K.A - K.a
def spare := 2 * K.gainSum^2 / K.gapA - K.gainSum

theorem a_one : 1 ≤ K.a := by
  apply le_of_mul_le_mul_right _ K.hL
  rw [one_mul, K.a_eq, K.D_eq]
  linarith only [mul_pos K.Ap K.hu, K.hw]

theorem minR : K.gapA + K.a / 2 ≤ K.R := by
  have hm : 0 ≤ K.A - K.τ * K.a := by linarith only [K.ha, K.small]
  have hr : K.A - K.τ * K.a ≤ K.R₀ := by
    apply le_of_mul_le_mul_right _ K.hD
    rw [K.R₀_eq]
    exact mul_le_mul_of_nonneg_left (sub_le_self K.z K.hp.le) hm |>.trans_eq (mul_comm ..)
  unfold gapA R
  linarith only [hr, mul_le_mul_of_nonneg_right K.half K.a_pos.le, mul_nonneg K.wt.le K.hd]

theorem minSum (ha : 0 < K.gapA) : K.A * K.gapA ≤ K.gainSum^2 := by
  have h : K.gapA + K.a / 2 ≤ K.gainSum := K.minR.trans (le_add_of_nonneg_right K.hy)
  have hh := mul_self_le_mul_self (show 0 ≤ K.gapA + K.a / 2 by
    linarith only [ha, K.a_pos]) h
  unfold gapA at hh ⊢
  linarith only [hh, sq_nonneg K.a]

private theorem reserve (ha : 0 < K.gapA) :
    K.gapA * (K.gainSum + K.a + 2 * K.y) + K.a^2 / 2 ≤ K.gapA * K.spare := by
  have hs : K.a + 2 * K.y ≤ 2 * (K.gainSum - K.gapA) := by
    unfold gainSum
    linarith only [K.minR]
  have h₁ := mul_le_mul_of_nonneg_left hs K.sum_pos.le
  have h₂ : K.gapA + K.a / 2 ≤ K.gainSum := K.minR.trans (le_add_of_nonneg_right K.hy)
  have h₃ := mul_le_mul_of_nonneg_right h₂ K.a_pos.le
  have h₄ := mul_le_mul_of_nonneg_right h₂ K.hy
  unfold spare
  rw [mul_sub, mul_div_cancel₀ _ ha.ne']
  linarith only [h₁, h₃, h₄, mul_nonneg K.a_pos.le K.hy]

private theorem ample (ha : 0 < K.gapA) :
    max 2 K.A + max 0 (K.gainSum - K.A) + 2 * K.y ≤ K.spare := by
  have hv : K.gapA + K.a / 2 ≤ K.gainSum := K.minR.trans (le_add_of_nonneg_right K.hy)
  have hw := K.reserve ha
  have h₁ : K.gainSum + K.a + 2 * K.y ≤ K.spare := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hw, sq_nonneg K.a]
  have h₂ : K.gapA + 3 * K.a / 2 + 2 * K.y ≤ K.spare := by linarith only [h₁, hv]
  have h₃ : 2 + 2 * K.y ≤ K.spare := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [ha, hw, sq_nonneg (K.gapA - K.a),
      mul_le_mul_of_nonneg_left hv ha.le, mul_le_mul_of_nonneg_left K.a_one ha.le,
      sq_nonneg K.gapA]
  have h₄ : K.A + 2 * K.y ≤ K.spare := by unfold gapA at h₂; linarith only [h₂, K.a_pos]
  rcases le_total K.gainSum K.A with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), add_zero, ← max_add_add_right]
    exact max_le h₃ h₄
  rw [max_eq_right (sub_nonneg.mpr h), ← max_add_add_right, ← max_add_add_right]
  apply max_le <;> linarith only [h₁, K.a_one, K.ha]

theorem spare_head (ha : 0 < K.gapA) :
    K.headCost ≤ K.z * (K.spare + K.A * K.excess) := by
  have h : 1 + 2 * K.y ≤ K.spare := by
    linarith only [K.ample ha, le_max_left (2 : ℝ) K.A, le_max_left 0 (K.gainSum - K.A)]
  linarith only [K.head_le, mul_le_mul_of_nonneg_left h K.zp.le]

theorem spare_tail (ha : 0 < K.gapA) :
    K.gainSum * K.x + K.A * K.tailCost ≤ K.z * (K.spare + K.A * K.excess) := by
  have h₀ := K.ample ha
  have hx : (K.gainSum + K.A) * K.x ≤ (2 + max 0 (K.gainSum - K.A)) * K.z := by
    have h := le_max_right 0 (K.gainSum - K.A)
    linarith only [K.ax_z, mul_le_mul_of_nonneg_right h K.xp.le,
      mul_le_mul_of_nonneg_left K.xz.le (le_max_left 0 (K.gainSum - K.A))]
  rcases le_total K.y 1 with hy | hy
  · have h : 2 + K.A * K.y ≤ max 2 K.A + 2 * K.y := by
      linarith only [mul_le_mul_of_nonneg_right (le_max_left (2 : ℝ) K.A)
        (sub_nonneg.mpr hy), mul_le_mul_of_nonneg_right (le_max_right (2 : ℝ) K.A) K.hy]
    linarith only [hx, mul_le_mul_of_nonneg_right h K.zp.le,
      mul_le_mul_of_nonneg_right h₀ K.zp.le, mul_le_mul_of_nonneg_left K.tail_small K.Ap.le]
  have h : 2 + K.A + (K.y - 1) ≤ max 2 K.A + 2 * K.y := by
    linarith only [hy, le_max_right (2 : ℝ) K.A]
  linarith only [hx, mul_le_mul_of_nonneg_right h K.zp.le,
    mul_le_mul_of_nonneg_right h₀ K.zp.le, mul_le_mul_of_nonneg_left K.tail_large K.Ap.le,
    mul_le_mul_of_nonneg_right K.au_z (sub_nonneg.mpr hy)]

end
end SPR.N5.FixedFirst.Frame
