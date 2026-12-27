import SPR.N5.FixedFourth.Domain

/-!
# Simultaneous estimates for the first contact correction

The last and the fourth corners share this correction. In the fourth
corner the original shear pays for both the shift of the constant
coefficient and the decrease in the interpolated odd value.
-/

namespace SPR.N5.FixedFourth.Band

noncomputable section

variable (K : Band)

theorem d_le : K.d ≤ 1 := by
  rw [d, div_le_iff₀ K.hH, one_mul]
  refine max_le K.hH.le (K.gBound.trans ?_)
  unfold H
  linarith only [K.hu, mul_nonneg K.hu.le K.hZ]

theorem d_small : K.d ≤ K.Y := by
  rw [d, div_le_iff₀ K.hH]
  refine max_le (mul_nonneg K.hY K.hH.le) (K.gBound.trans ?_)
  have hh : K.u ≤ K.H := by
    unfold H
    linarith only [K.hu, mul_nonneg K.hu.le (add_nonneg K.hY K.hZ)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hh K.hY

private theorem transport : K.Y * (K.v + K.w) ≤ K.Z + 5 := by
  have h₁ : (K.Y * K.L) * (K.v - K.w) ≤ K.v - K.w + K.Z * K.L := by
    rw [K.YL]
    linarith only [K.price, mul_le_mul_of_nonneg_right K.yJ (sub_nonneg.mpr K.wv.le)]
  apply le_of_mul_le_mul_right _ K.hl
  linarith only [h₁, K.pay, K.uz, K.wv, K.hu, K.hw]

theorem d_last : K.d * (K.z - K.p) ≤ K.u := by
  rcases le_or_gt K.G 0 with hg | hg
  · rw [d, max_eq_left hg, zero_div, zero_mul]
    exact K.hu.le
  have ha := K.active hg
  have h₁ : K.Y * (K.z - K.p) ≤ K.H := by
    have h₂ : K.z - K.p = K.u + K.v + K.w := by unfold u v w; ring
    rw [h₂]
    unfold H
    linarith only [K.transport, ha, mul_nonneg (show 0 ≤ K.u - 1 by linarith) K.hZ]
  apply le_of_mul_le_mul_right _ K.hH
  have h₂ := K.dH.trans (max_eq_right hg.le)
  linarith only [congrArg (fun y : ℝ ↦ y * (K.z - K.p)) h₂,
    mul_le_mul_of_nonneg_right K.gBound (sub_nonneg.mpr K.pz.le),
    mul_le_mul_of_nonneg_left h₁ K.hu.le]

theorem d_total : K.u * K.d ≤ K.u - K.Y - K.Z := by
  rcases le_or_gt K.G 0 with hg | hg
  · rw [d, max_eq_left hg, zero_div, mul_zero]
    linarith only [K.limit]
  have ha := K.active hg
  have h₁ : 0 ≤ 2 * K.u * (K.u + 1) - K.Y := by
    linarith only [K.limit, K.hZ, K.hu, sq_nonneg K.u]
  have h₂ := K.dH.trans (max_eq_right hg.le)
  apply le_of_mul_le_mul_right _ K.hH
  rw [mul_assoc, h₂]
  unfold G H
  linarith only [h₁, mul_nonneg (show 0 ≤ K.u^2 - 1 by nlinarith) K.hZ,
    mul_nonneg K.hu.le (sq_nonneg K.Y), mul_nonneg K.hu.le (mul_nonneg K.hY K.hZ)]

/-- The ordinary odd width bounds the extra cost on the physical lower edge. -/
private theorem shear (hg : 0 < K.G) : K.G * K.L ≤ (K.u - 1 - K.v) * K.J := by
  have ha := K.active hg
  have h₁ : K.G ≤ (K.u - 2) * K.Y - 1 - K.Z := by
    unfold G
    linarith only [K.hZ, sq_nonneg K.Y, mul_nonneg K.hY K.hZ, sq_nonneg K.Z]
  have h₂ : (K.u - 2) * K.Y * K.L ≤ (K.u - 2) * (1 + K.J) := by
    rw [mul_assoc, K.YL]
    exact mul_le_mul_of_nonneg_left K.yJ (by linarith)
  linarith only [mul_le_mul_of_nonneg_right h₁ K.hl.le, h₂, K.price, K.ul,
    mul_le_mul_of_nonneg_left K.w_one.le K.gain]

/-- The term Lu covers the loss in τ(m-j) besides the z² term. -/
theorem d_fourth : K.d * (K.z^2 + K.L * K.u) ≤ K.J * K.u := by
  rcases le_or_gt K.G 0 with hg | hg
  · rw [d, max_eq_left hg, zero_div, zero_mul]
    exact mul_nonneg K.gain K.hu.le
  have h₁ : (K.u - 1 - K.v) * (K.z^2 + K.L * K.u) ≤ K.L * K.u * (2 * K.u + 1) := by
    have hv := K.hv
    have hu := K.hu
    have hz : K.z = K.u + K.v + 1 := by unfold u v; ring
    rw [← K.uz, hz]
    linarith only [mul_pos (sq_pos_of_pos hu) hv, sq_nonneg K.u,
      mul_pos hu (sq_pos_of_pos hv), mul_pos hu hv, hu,
      pow_pos (add_pos hv zero_lt_one) 3]
  have h₂ : 2 * K.u + 1 ≤ K.H := le_add_of_nonneg_right
    (mul_nonneg K.hu.le (add_nonneg K.hY K.hZ))
  apply le_of_mul_le_mul_right _ (mul_pos K.hH K.hl)
  have h₃ := K.dH.trans (max_eq_right hg.le)
  have h₄ := add_pos (sq_pos_of_pos K.z_pos) (mul_pos K.hl K.hu)
  linarith only [congrArg (fun a : ℝ ↦ a * K.L * (K.z^2 + K.L * K.u)) h₃,
    mul_le_mul_of_nonneg_right (K.shear hg) h₄.le,
    mul_le_mul_of_nonneg_right h₁ K.gain,
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg (mul_pos K.hl K.hu).le K.gain)]

end
end SPR.N5.FixedFourth.Band
