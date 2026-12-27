import SPR.N8.Infinity.LeftBound

/-!
# Moving and fixed tests on the right

The moving parameter gives an open interval and a strict upper bound
on the middle scale. At fixed parameters retain the cost of the actual
right root until the last step.
-/

namespace SPR.N8.Infinity.Model

open Set

noncomputable section

variable (M : Model) {t : ℝ}

theorem right_fixed (ht : t ∈ Ico (0 : ℝ) 1) :
    let c := M.chart
    (1 - t) * (1 - c.J) * (1 - c.J * t) * (1 + c.k * t) * (1 + c.α * c.k) * (1 - c.r) <
      (1 - c.w * t) ^ 4 := by
  let c := M.chart
  have h := M.norm_right ht
  have hy := sub_pos.mpr ((mul_lt_of_lt_one_right c.f_pos ht.2).trans c.f_lt)
  have hz := sub_pos.mpr ((mul_lt_of_lt_one_right c.h_pos ht.2).trans
    (c.h_lt.trans c.r_one))
  have hh := pow_le_pow_left₀ (mul_pos hy hz).le (c.right_pair ht) 2
  rw [mul_pow,← pow_mul] at hh
  convert h.trans_le hh using 1
  ring

theorem moving_right (ht : t ∈ Ico (0 : ℝ) 1) (he : (2 - M.chart.f) * t = 1) :
    let c := M.chart
    (1 - c.J) * (1 - c.J * t) * (1 + c.k * t) * (1 + c.α * c.k) < 4 * t * (1 - c.w * t) ^ 2 := by
  let c := M.chart
  let X := (1-c.J)*(1-c.J*t)*(1+c.k*t)*(1+c.α*c.k)
  have h : X*(1-t)*(1-c.r) < (1-c.f*t)^2*(1-c.h*t)^2 := by
    convert M.norm_right ht using 1
    dsimp only [X,c]
    ring
  have hh := transport (sub_pos.mpr c.r_one) (sub_pos.mpr c.f_lt) (sq_nonneg _)
    h ((c.right_move ht).trans_eq (mul_comm ..))
  have h₁ : 1-c.f*t = 2*(1-t) := by linarith
  have h₂ : 1-t = t*(1-c.f) := by linarith
  rw [h₁,mul_pow,pow_two (1-t),h₂] at hh
  apply lt_of_mul_lt_mul_right _ (mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr c.f_lt)).le
  change X * _ < _
  rw [← mul_assoc,h₂]
  apply hh.trans_eq
  dsimp only [c]
  ring

/-- The right window supplies a strict test at an interior point. -/
theorem right_exists :
    let c := M.chart
    ∃ t ∈ Ioo (1 / (2 - c.w)) 1, (1 - c.J) * (1 - c.J * t) * (1 + c.k * t) * (1 + c.α * c.k) <
      4 * t * (1 - c.w * t) ^ 2 := by
  let c := M.chart
  have h : 1 < 2-c.f := by linarith only [c.f_lt]
  have hp := zero_lt_one.trans h
  have ht : 1/(2-c.f) < 1 := (div_lt_one hp).mpr h
  refine ⟨1/(2-c.f),⟨one_div_lt_one_div_of_lt hp (by linarith only [c.w_upper]),ht⟩,?_⟩
  exact M.moving_right ⟨(one_div_pos.mpr hp).le,ht⟩ (by change (2-c.f)*_ = _; field_simp)

/-- No compactness argument or uniform separation from three is needed. -/
theorem k_bound : M.chart.k < 3 := by
  let c := M.chart
  obtain ⟨t,⟨hl,ht⟩,h⟩ := M.right_exists
  have h₁ : 0 < 2-c.w := by linarith only [c.w_one]
  have ht₀ := (one_div_pos.mpr h₁).trans hl
  have hw : c.w ≤ t := by
    apply le_trans _ hl.le
    rw [le_div_iff₀ h₁]
    nlinarith only [sq_nonneg (1-c.w)]
  have hj : c.J < c.w*t := M.J_w.trans_le
    (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hw c.w_pos.le)
  have hp := sub_pos.mpr ((mul_lt_of_lt_one_right c.w_pos ht).trans c.w_one)
  have hs : (1-c.w*t)^2*(1+c.k*t) <
      4*t*(1-c.w*t)^2 := by
    apply lt_of_le_of_lt _ h
    rw [pow_two]
    have hv := mul_lt_of_lt_one_right c.J_pos ht
    have hk := c.k_pos
    have ha := c.α_pos
    apply le_trans _ (le_mul_of_one_le_right _ (le_add_of_nonneg_right
      (mul_pos ha hk).le))
    · exact mul_le_mul_of_nonneg_right (mul_le_mul (sub_le_sub_left hj.le _)
        (sub_le_sub_left (hv.trans hj).le _) hp.le (sub_pos.mpr M.J_one).le) (by positivity)
    · have h₂ := sub_pos.mpr M.J_one
      have h₃ := sub_pos.mpr (hv.trans M.J_one)
      positivity
  rw [mul_comm (4*t)] at hs
  have hv := lt_of_mul_lt_mul_left hs (sq_nonneg _)
  apply lt_of_mul_lt_mul_right _ ht₀.le
  linarith only [hv,ht]

end
end SPR.N8.Infinity.Model
