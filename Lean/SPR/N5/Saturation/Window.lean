import SPR.N5.Saturation.Reserve

/-!
# The second odd root and its simultaneous constraints

The lower bounds protect the two tangent regions and the large - frequency
tail. Only one upper bound is needed, coming from the lowest corner.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

/-- Sufficient inequalities on the free second root of the odd numerator. -/
structure Window (k : ℝ) : Prop where
  twice : 2 * K.z ≤ k
  cap : K.gainSum * K.z < k * K.R
  first : K.headCost ≤ (k - K.z) * K.gainSum
  last : K.gainSum * K.x + K.A * K.tailCost ≤ (k - K.z) * K.gainSum
  small : k * K.τ * K.gapA ≤ K.gainSum * K.z

private theorem window_bound (ha : 0 < K.gapA) {k : ℝ}
    (hk : k * K.τ * K.gapA = K.gainSum * K.z) :
    K.z * (K.spare + K.A * K.excess) ≤ (k - K.z) * K.gainSum := by
  have h₁ : k * K.gapA = K.gainSum * K.z * K.M := by
    linear_combination K.M * hk - k * K.gapA * K.wt_eq
  have h₂ : 2 + K.excess ≤ K.M := by
    unfold M excess
    linarith only [mul_nonneg K.hu.le K.hd]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (sq_nonneg K.gainSum) K.zp.le)
  have h₄ := mul_le_mul_of_nonneg_left (K.minSum ha) (mul_nonneg K.zp.le K.excess_pos)
  apply le_of_mul_le_mul_right _ ha
  unfold spare
  have h₅ := div_mul_cancel₀ (2 * K.gainSum^2) ha.ne'
  linarith only [h₃, h₄, congrArg (fun r : ℝ ↦ K.z * r) h₅,
    congrArg (fun r : ℝ ↦ K.gainSum * r) h₁]

private theorem bounded (ha : 0 < K.gapA) : ∃ k : ℝ, K.Window k := by
  let k := K.gainSum * K.z / (K.τ * K.gapA)
  have hk : k * K.τ * K.gapA = K.gainSum * K.z := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (mul_pos K.wt ha).ne'
  have hp : 0 < k := div_pos (mul_pos K.sum_pos K.zp) (mul_pos K.wt ha)
  have h₁ : K.gapA < K.R := by linarith only [K.minR, K.a_pos]
  have h₂ : K.gapA ≤ K.gainSum := h₁.le.trans (le_add_of_nonneg_right K.hy)
  have h₃ := K.window_bound ha hk
  refine ⟨k, ?_, ?_, (K.spare_head ha).trans h₃, (K.spare_tail ha).trans h₃, hk.le⟩
  · apply le_of_mul_le_mul_right _ ha
    linarith only [hk, mul_le_mul_of_nonneg_left K.half (mul_pos hp ha).le,
      mul_le_mul_of_nonneg_right h₂ K.zp.le]
  · linarith only [hk, mul_lt_mul_of_pos_left h₁ hp, mul_pos hp ha,
      mul_le_mul_of_nonneg_left K.half (mul_pos hp ha).le]

private theorem unbounded (ha : K.gapA ≤ 0) : ∃ k : ℝ, K.Window k := by
  let d := max K.headCost (K.gainSum * K.x + K.A * K.tailCost)
  let k := max (2 * K.z) (max (K.gainSum * K.z / K.R + 1) (K.z + d / K.gainSum))
  have hz : 2 * K.z ≤ k := le_max_left ..
  have hc := le_trans (le_max_left (K.gainSum * K.z / K.R + 1) (K.z + d / K.gainSum))
    (le_max_right (2 * K.z) _)
  have hd := le_trans (le_max_right (K.gainSum * K.z / K.R + 1) (K.z + d / K.gainSum))
    (le_max_right (2 * K.z) _)
  change K.gainSum * K.z / K.R + 1 ≤ k at hc
  change K.z + d / K.gainSum ≤ k at hd
  have hp : 0 ≤ k := by linarith only [hz, K.zp]
  have h : d ≤ (k - K.z) * K.gainSum := (div_le_iff₀ K.sum_pos).mp (by linarith only [hd])
  refine ⟨k, hz, (div_lt_iff₀ K.R_pos).mp ?_, (le_max_left ..).trans h,
    (le_max_right ..).trans h, ?_⟩
  · linarith only [hc]
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp K.wt.le) ha).trans
      (mul_pos K.sum_pos K.zp).le

theorem window : ∃ k : ℝ, K.Window k := by
  rcases le_or_gt K.gapA 0 with ha | ha
  · exact K.unbounded ha
  · exact K.bounded ha

end
end SPR.N5.FixedFirst.Frame
