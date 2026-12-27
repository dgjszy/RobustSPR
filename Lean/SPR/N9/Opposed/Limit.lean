import SPR.N9.Opposed.Window

/-!
# The true last contact bounds the normalized late distance
-/

namespace SPR.N9.Opposed

noncomputable section


open Real

namespace Window

variable (h : Window)


theorem bound : h.X*(h.t-h.Y) ≤ h.m + h.J := by
  rw [mul_sub,h.XY]
  by_cases hf : (1-h.t)*h.X ≤ 1
  · have hm : 1-h.m ≤ (1-h.t)*(1+h.J)*h.X := h.early
    linarith only [hm,mul_le_mul_of_nonneg_left hf h.Jp.le]
  linarith only [h.Jp,h.m₀,lt_of_not_ge hf]

theorem XD : h.X*h.D = h.n^2*(1+h.b)+h.b^2*(1+h.n)+h.n*h.b := by
  rw [D,mul_sub,h.XY]
  unfold X
  ring

theorem Dp : 0 < h.D := by
  apply pos_of_mul_pos_right _ h.Xp.le
  rw [h.XD]
  have := h.np
  have := h.bp
  positivity

theorem last : h.p*h.D < h.n*h.b*h.Y := by
  have hu : h.p*(h.t-h.Y) ≤ h.p*h.m + h.J*(h.p+h.t) := by
    have hl : h.t-h.Y ≤ h.m + h.J := by
      rw [← mul_le_mul_iff_right₀ h.Xp]
      exact h.bound.trans (le_mul_of_one_le_left (add_nonneg h.m₀ h.Jp.le) h.large.le)
    linarith only [mul_le_mul_of_nonneg_left hl h.pp.le,mul_pos h.Jp h.pT]
  have hq : (h.p+h.t)*(h.p-h.J) ≤ (h.p+h.Y)*(h.p+h.m) := by
    linarith only [hu,mul_nonneg h.Yp.le h.m₀]
  have hl : h.p^3 < (h.p+h.Y)*(h.n-h.p)*(h.b-h.p) := by
    apply lt_of_mul_lt_mul_left _ (add_pos_of_pos_of_nonneg h.pp h.m₀).le
    linarith only [h.late,mul_le_mul_of_nonneg_right hq
      (mul_pos (sub_pos.mpr h.pn) (sub_pos.mpr h.pb)).le]
  apply lt_of_mul_lt_mul_left _ (add_pos one_pos h.pp).le
  have key : h.n*h.b - h.Y*(h.n+h.b) = h.n*h.b*h.Y - h.D := by
    unfold D
    have := h.XY
    unfold X at this
    linarith only [this]
  unfold D at *
  linarith only [hl,congrArg (fun t : ℝ ↦ t*h.p) key]

end Window

end
end SPR.N9.Opposed

