import SPR.N5.Saturation.Reserve

/-!
# The affine low - frequency estimate at its two endpoints

The second endpoint uses L² ≥ (L + 2)w when the shear alone cannot
certify the small - frequency price.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

def weight := 1 / K.w + 1 / K.x

theorem weight_pos : 0 < K.weight := add_pos (one_div_pos.mpr K.hw) (one_div_pos.mpr K.xp)

theorem weight_zero : K.z ≤ K.L * K.weight := by
  have h₁ : K.w ≤ K.L / K.x := by
    rw [le_div_iff₀ K.xp]
    have hh := K.C_lt
    unfold C at hh
    unfold w
    linarith only [hh, mul_le_mul_of_nonneg_left K.hx.le K.hp.le]
  have h₂ : K.L + K.p ≤ K.L / K.w := by
    rw [le_div_iff₀ K.hw]
    have hh : K.w ≤ K.L := by linarith only [K.C_lt, K.C_eq, K.hu]
    have h₃ := mul_le_mul_of_nonneg_left hh K.hp.le
    unfold w at h₃ ⊢
    linarith only [h₃]
  unfold weight
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, mul_one]
  linarith only [h₁, h₂, show K.L + K.p + K.w = K.z by unfold L w; ring]

private theorem gap_lower (ha : 0 < K.gapA) : (K.L + 2) * K.w ≤ K.L^2 := by
  have h₁ : K.w ≤ K.e * K.L := by
    have hh := mul_pos ha K.hL
    unfold gapA at hh
    unfold e
    linarith only [hh, K.a_eq, K.D_eq, mul_pos K.Ap K.hu]
  have h₂ : K.w + 2 * K.e ≤ K.L := by
    linarith only [K.L_eq, K.C_eq, K.hu, K.hg, mul_le_mul_of_nonneg_left K.hx.le K.he]
  linarith only [h₁, mul_le_mul_of_nonneg_right h₂ K.hL.le]

private theorem bounded_L (ha : 0 < K.gapA) (hl : K.L ≤ 2) :
    2 + K.p * K.L / K.z ≤ K.L / K.w := by
  have h₁ : 0 ≤ -K.L^3 - K.L^2 * K.w + 3 * K.L^2 - 2 * K.L * K.w + 8 * K.L + 4 := by
    linarith only [K.hL, mul_le_mul_of_nonneg_left hl (sq_nonneg K.L),
      mul_le_mul_of_nonneg_left K.hw1 (sq_nonneg K.L),
      mul_le_mul_of_nonneg_left K.hw1 K.hL.le]
  have h₂ := mul_nonneg (sub_nonneg.mpr (K.gap_lower ha)) h₁
  rw [le_div_iff₀ K.hw]
  apply le_of_mul_le_mul_right _ K.zp
  rw [mul_right_comm, add_mul, div_mul_cancel₀ _ K.zp.ne']
  rw [show K.z = K.L + 1 by unfold L; ring, show K.p = 1 - K.w by unfold w; ring]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos
    (show 0 < K.L + 2 by linarith only [K.hL]))
  linarith only [h₂, mul_nonneg K.hL.le (mul_nonneg (sq_nonneg (K.L - 2))
    (sq_nonneg (K.L + 1)))]

private theorem high_L (hl : 2 ≤ K.L) :
    2 + K.p * K.L / K.z ≤ K.L / K.w + 2 - K.L := by
  have h₁ : K.p * K.L / K.z ≤ K.p := by
    rw [div_le_iff₀ K.zp]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) K.hp.le
  have h₂ : K.p + K.L ≤ K.L / K.w := by
    rw [le_div_iff₀ K.hw]
    have hh := mul_le_mul_of_nonneg_left hl K.hp.le
    unfold w
    linarith only [hh, K.hp, sq_nonneg K.p]
  linarith only [h₁, h₂]

private theorem min_weight (ha : 0 < K.gapA) :
    2 + K.p * K.L / K.z ≤ (K.L + K.u) * K.weight - K.L := by
  have hu : K.u ≤ K.u / K.w := by
    rw [le_div_iff₀ K.hw]
    exact mul_le_of_le_one_right K.hu.le K.hw1
  unfold weight
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, mul_one, add_div]
  rcases le_total K.L 2 with hl | hl
  · have hv : K.L - K.u ≤ (K.L + K.u) / K.x := by
      rw [le_div_iff₀ K.xp, show K.x = K.u + 1 by unfold u; ring]
      linarith only [sq_nonneg K.u, mul_le_mul_of_nonneg_right hl K.hu.le]
    linarith only [hu, hv, K.bounded_L ha hl]
  have hv : 2 - K.u ≤ (K.L + K.u) / K.x := by
    rw [le_div_iff₀ K.xp, show K.x = K.u + 1 by unfold u; ring]
    linarith only [hl, sq_nonneg K.u]
  linarith only [hu, hv, K.high_L hl]

theorem weight_half (ha : 0 < K.gapA) :
    2 * K.z ≤ (K.L + K.u) * K.weight + K.L * K.D / K.z := by
  have h : K.p * K.L / K.z + K.L * K.D / K.z = K.L := by
    rw [← add_div, div_eq_iff K.zp.ne']
    unfold D
    ring
  linarith only [h, K.min_weight ha, show K.z = K.L + 1 by unfold L; ring]

end
end SPR.N5.FixedFirst.Frame
