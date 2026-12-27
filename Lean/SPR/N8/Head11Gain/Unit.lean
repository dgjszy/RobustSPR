import SPR.N8.Head11Gain.Bound

/-!
# A direct bound below one without ordering ξ and b
-/

namespace SPR.N8.Head11Gain

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem unit_π : R.c * R.π < R.i * (R.c + R.π - 1) := by
  linarith only [H.unit, mul_pos H.rp (sub_pos.mpr H.i1),
    mul_pos (sub_pos.mpr H.ci) (sub_pos.mpr H.ξπ)]

theorem spread_paid :
    R.b * (R.π - R.c) * (1 - R.c) < R.π * (R.c - R.b) * (R.c - R.z) := by
  have h := mul_pos (mul_pos H.bpos (sub_pos.mpr H.cπ)) (sub_pos.mpr H.bc)
  linarith only [H.spread, h, mul_pos (mul_pos H.πp (sub_pos.mpr H.bc)) (sub_pos.mpr H.bc)]

/-- Weighted average of the two candidate upper bounds. -/
theorem mix {x : ℝ} (hx : 2 * R.c - 1 ≤ x) (hz : R.c - R.z ≤ x) :
    R.b * (R.c + R.π - 1) < R.π * x := by
  apply lt_of_mul_lt_mul_left _ H.cp.le
  linarith only [H.spread_paid, mul_le_mul_of_nonneg_left hx (mul_pos H.bpos H.πp).le,
    mul_le_mul_of_nonneg_left hz (mul_pos H.πp (sub_pos.mpr H.bc)).le]

theorem beta_cut (hc : R.a * (R.c + R.π - 1) < R.π * (R.c - R.z)) : R.β < 1 := by
  have h : R.c * R.a < R.i * (R.c - R.z) := by
    apply lt_of_mul_lt_mul_right _ H.πp.le
    linarith only [mul_lt_mul_of_pos_left H.unit_π H.ap, mul_lt_mul_of_pos_left hc H.ip]
  apply lt_of_mul_lt_mul_right _ (mul_pos H.cp (sub_pos.mpr H.ai)).le
  linarith only [h, H.price]

theorem beta_c : R.β * R.c < 3 / 5 := by
  have h := mul_lt_mul_of_pos_right H.β_rate H.cp
  rw [mul_right_comm, Frame.rate, div_mul_cancel₀ _ H.cp.ne'] at h
  refine h.trans ?_
  have h₁ := H.z_half.trans (mul_lt_mul_of_pos_left H.bπ (sub_pos.mpr H.z2))
  have hp := H.πp
  field_simp
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr H.z1).le
  linarith only [h₁, mul_nonneg H.πp.le (sq_nonneg (10 * R.z - 3)), H.πp]

theorem small_a (hz : 2 / 5 < R.z) : 2 * R.a < R.b := by
  apply lt_of_mul_lt_mul_left _ (mul_pos H.zp (sub_pos.mpr H.z1)).le
  have h : 1 - 2 * R.z < R.z * (1 - R.z) := by
    linarith only [hz, mul_pos (sub_pos.mpr hz) (sub_pos.mpr H.z2)]
  linarith only [H.z_half, mul_lt_mul_of_pos_right h H.bpos]

/-- The strict bound uses only the upper-root spread and the early unit
crossing. It applies on both sides of ξ=b. -/
theorem beta_lt : R.β < 1 := by
  rcases le_or_gt (3 / 5) R.c with h|h
  · exact lt_of_mul_lt_mul_right ((H.beta_c.trans_le h).trans_eq (one_mul R.c).symm) H.cp.le
  have hp := pos_of_mul_pos_right ((mul_pos H.cp H.πp).trans H.unit_π) H.ip.le
  apply H.beta_cut
  rcases le_or_gt (R.c + R.z) 1 with k|k
  · exact (mul_lt_mul_of_pos_right H.ab hp).trans
      (H.mix (by linarith only [k]) le_rfl)
  · have ha := H.small_a (by linarith only [h, k])
    have he := H.mix (x := 2 * (R.c - R.z)) (by linarith only [H.z2])
      (by linarith only [H.zc])
    linarith only [he, mul_lt_mul_of_pos_right ha hp]

end Valid

end
end SPR.N8.Head11Gain
