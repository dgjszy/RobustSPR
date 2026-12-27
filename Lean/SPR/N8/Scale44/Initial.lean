import SPR.N8.Scale44.Margin

/-!
# First distance bounds, before the price comparisons
-/

namespace SPR.N8.Scale44

open Polynomial

noncomputable section

namespace Early

variable {G : Geometry} (E : Early G)

include E

theorem chord_bound : G.a * (G.c - G.w) < (G.b - G.w) * (G.a - G.c) * G.μ := by
  have ha := G.ap
  have hw := sub_pos.mpr G.wa
  have hc := sub_pos.mpr (G.cb.trans G.ba)
  have hb := sub_pos.mpr G.ba
  have hh := E.chord
  field_simp at hh
  unfold Geometry.μ
  field_simp
  linarith only [hh]

theorem μp : 0 < G.μ := pos_of_mul_pos_right
  ((mul_pos G.ap (sub_pos.mpr G.wc)).trans E.chord_bound)
  (mul_pos (sub_pos.mpr G.wb) (sub_pos.mpr (G.cb.trans G.ba))).le

theorem alpha_bound :
    (G.i - G.w) * (G.a - G.c) * (G.w / G.a * G.rate G.b) / ((G.c - G.w) * (G.a - G.w)) <
      G.alpha := by
  have h₁ := sub_pos.mpr G.wi
  have h₂ := sub_pos.mpr (G.cb.trans G.ba)
  have h₃ := sub_pos.mpr G.wc
  have h₄ := sub_pos.mpr G.wa
  have u_0 := G.Kp
  have u_1 := G.Np
  have u_2 := G.yp
  have u_3 := G.wp
  have u_4 := G.ap
  refine lt_trans (lt_of_le_of_lt ?_ E.toll) ?_
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left G.rate_mono (by positivity)) (by positivity)) (by positivity)
  unfold Geometry.alpha
  rw [mul_div_assoc]
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_left _ h₁
  refine lt_trans ?_ (lt_add_of_pos_right _ (by positivity))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [G.yK]

theorem alpha_pos : 0 <
      G.alpha := by
  have h₁ := sub_pos.mpr G.wi
  have h₂ := sub_pos.mpr (G.cb.trans G.ba)
  have h₃ := sub_pos.mpr G.wc
  have h₄ := sub_pos.mpr G.wa
  have h₅ := zero_lt_one.trans G.rate_gt
  have u_0 := G.wp
  have u_1 := G.ap
  exact lt_trans (by positivity) E.alpha_bound

theorem main :
    G.w * G.rate G.b * (G.i - G.w) < G.μ * G.alpha * (G.a - G.w) * (G.b - G.w) := by
  have h₁ := sub_pos.mpr G.wa
  have h₂ := sub_pos.mpr (G.cb.trans G.ba)
  have h₃ := sub_pos.mpr G.wc
  have h₄ := G.ap
  have hh := E.alpha_bound
  field_simp at hh
  apply lt_of_mul_lt_mul_left _ h₂.le
  linarith only [hh,mul_lt_mul_of_pos_right E.chord_bound (mul_pos E.alpha_pos h₁)]

end Early

end
end SPR.N8.Scale44
