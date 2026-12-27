import SPR.N9.ProjectedGap.Price

/-!
# A bound on the change of the early gain using no amplitude information
-/
namespace SPR.N9.ProjectedGap
noncomputable section
open GapCost

variable {r s c v e ξ : ℝ} {D H V S T Y X U B : ℝ}

def angle (r s c v e : ℝ) :=
  (s - c) / (v - c) - (e - r) * (v - s) / ((v - r) * (v - e))

theorem angle_eq (hr : r < c) (hc : c < s) (hv : s < v) (he : ξ < s) :
    angle r s c v ξ = 1 - gain r s c ξ v * discount r c ξ v := by
  have h₁ := sub_pos.mpr (hc.trans hv)
  have h₂ := sub_pos.mpr (hr.trans (hc.trans hv))
  have h₃ := sub_pos.mpr (he.trans hv)
  unfold angle gain discount
  field_simp
  ring

theorem lower_angle (hr : r < s) (hv : s < v) (he : e < v) (hm : ξ ≤ e) :
    angle r s c v e ≤ angle r s c v ξ := by
  have h₁ := sub_pos.mpr (hr.trans hv)
  have h₂ := sub_pos.mpr he
  have h₃ := sub_pos.mpr (hm.trans_lt he)
  unfold angle
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (mul_pos h₁ h₃) (mul_pos h₁ h₂)]
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg (v - r)) (sub_pos.mpr hv).le)
    (sub_nonneg.mpr hm)]

theorem compare_loss (hs : S ≤ D) (hd : 0 < D) (hb : D ≤ B)
    (hh : B ≤ H) (ht : B ≤ T) :
    loss D S H T ≤ loss B S H T := by
  refine rebate_mono (mul_le_mul hb (sub_le_sub_right hb _)
    (sub_nonneg.mpr hs) (hd.le.trans hb)) ?_
  exact mul_le_mul (sub_le_sub_left hb _) (sub_le_sub_left hb _)
    (sub_nonneg.mpr ht) (sub_nonneg.mpr (hb.trans hh))

theorem turn (hv : 0 < V) (hd : V < D) (hx : D < X) (hy : X < Y)
    (hh : X < H) (ht : X < T)
    (he : T * (D - V) < D * (X - V))
    (hp : U * ((H - V) * (Y - V) / (D - V)) < rebate (D - S) ((H - D) * (Y - D) / (D - V))) :
    U * (T * (H - V)) < loss D S H T := by
  have h₀ := hv.trans hd
  have h₃ := sub_pos.mpr hd
  have h₄ := sub_pos.mpr (hx.trans hh)
  have hh₀ := sub_pos.mpr (hd.trans (hx.trans hh))
  have ht₀ := h₀.trans (hx.trans ht)
  by_cases hu : U < 0
  · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos hu (mul_pos ht₀ hh₀))
      (by unfold loss rebate; positivity)
  have hA := (boost hv hd hx hy he).1
  have ha : (H - D) * (T - D) ≤ D * ((H - D) * (Y - D) / (D - V)) := by
    rw [← mul_div_assoc, le_div_iff₀ h₃]
    linarith only [mul_lt_mul_of_pos_left hA h₄]
  have hr : D * rebate (D - S) ((H - D) * (Y - D) / (D - V)) ≤ loss D S H T := by
    rw [scale_rebate h₀]
    exact rebate_mono le_rfl ha
  have hc : T * (H - V) < D * ((H - V) * (Y - V) / (D - V)) := by
    rw [← mul_div_assoc, lt_div_iff₀ h₃]
    linarith only [mul_lt_mul_of_pos_right
      (he.trans (mul_lt_mul_of_pos_left (sub_lt_sub_right hy V) h₀)) hh₀]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc.le (le_of_not_gt hu)) ?_
  rw [mul_left_comm]
  exact (mul_lt_mul_of_pos_left hp h₀).trans_le hr

end
end SPR.N9.ProjectedGap
