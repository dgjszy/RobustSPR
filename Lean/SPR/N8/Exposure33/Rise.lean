import SPR.N8.Exposure33.Model

/-!
# A relative secant bound for the comparison angle
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem rise_eq {u t : ℝ} (hu : B.A < u) (h : u ≤ t) :
    B.model u / B.model t - 1 =
      (t - u) * (B.s * B.g₀) / (u * (t - B.s)) * ((1 + t / (u - B.A)) / (t - B.g₀)) := by
  have ht := hu.trans_le h
  have h₁ := sub_pos.mpr hu
  have h₂ := sub_pos.mpr (H.g₀A.trans ht)
  have h₃ := sub_pos.mpr ((H.si.trans H.iA).trans ht)
  have hu' := H.Ap.trans hu
  have ht' := H.Ap.trans ht
  have ha := sub_pos.mpr ht
  rw [H.model_eq ht, Frame.model]
  field_simp
  unfold Frame.g₀
  ring

theorem model_sec {u t : ℝ} (hu : B.A < u) (h : u ≤ t) :
    B.sec u t ≤ B.model u / B.model t - 1 := by
  have ht := hu.trans_le h
  have ho := sub_pos.mpr ((H.si.trans H.iA).trans hu)
  have h₁ := sub_pos.mpr hu
  have h₂ := sub_pos.mpr (H.g₀A.trans ht)
  have h₃ := sub_pos.mpr ((H.si.trans H.iA).trans ht)
  have hu' := H.Ap.trans hu
  have ht' := H.Ap.trans ht
  have hc := sub_nonneg.mpr h
  have hs := H.sp
  have hg := H.g₀p
  rw [H.rise_eq hu h]
  apply le_trans (b := (t - u) * (B.s * B.g₀) / (u * (t - B.s)) * ((1 + t / (u - B.s)) / t))
  · unfold Frame.sec
    field_simp
    exact le_of_eq (by ring)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div₀ (by positivity) _ h₂ (sub_lt_self t hg).le
    exact add_le_add le_rfl (div_le_div_of_nonneg_left ht'.le h₁
      (sub_le_sub_left (H.si.trans H.iA).le _))

end Valid

end
end SPR.N8.Data33
