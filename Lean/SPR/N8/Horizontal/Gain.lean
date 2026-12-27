import SPR.N8.Horizontal.Mass
import SPR.N8.Horizontal.Growth

/-!
# A strict lower bound for the first reading
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Chord Middle

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)

private theorem refine_gap {c d g y r : ℝ} (hc : c < d) (hd : d < g) (hg : g < y)
    (hy : y < r) :
    (y - c) ^ 2 / ((g - c) * (r - c)) - (y - d) ^ 2 / ((g - d) * (r - d)) ≤
      (y - c) / (r - c) - (y - d) / (r - d) := by
  have h₁ := sub_pos.mpr (hc.trans hd)
  have h₂ := sub_pos.mpr hd
  have h₃ := sub_pos.mpr (hc.trans (hd.trans (hg.trans hy)))
  have h₄ := sub_pos.mpr (hd.trans (hg.trans hy))
  have ha : (y-g)/(r-c) ≤ (y-g)/(r-d) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hg.le) h₄ (sub_le_sub_left hc.le _)
  have hb : (y-c)/(g-c) ≤ (y-d)/(g-d) := by
    rw [div_le_div_iff₀ h₁ h₂]
    linarith only [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hg)]
  have hm := mul_le_mul hb ha (div_nonneg (sub_nonneg.mpr hg.le) h₃.le)
    (div_nonneg (sub_nonneg.mpr (hd.trans hg).le) h₂.le)
  have he (t : ℝ) (ht : t < g) :
      (y-t)^2/((g-t)*(r-t)) = (y-t)/(r-t)+(y-t)/(g-t)*((y-g)/(r-t)) := by
    have := sub_pos.mpr ht
    have := sub_pos.mpr (ht.trans (hg.trans hy))
    field_simp
    ring
  rw [he c (hc.trans hd),he d hd]
  linarith only [hm]

theorem price : (P.δ - P.c) * (P.δ - P.d) < P.toLayout.first * (P.δ - P.y) := by
  have ha := sub_pos.mpr P.dg'
  have hb := sub_pos.mpr (P.dy.trans P.yδ)
  have hc := sub_pos.mpr (P.cy.trans P.yδ)
  have ht := mul_le_mul_of_nonneg_right P.growth
    (show 0 ≤ (P.y-P.d)^2/((P.g-P.d)*(P.δ-P.d)) by positivity)
  have hg := mul_le_mul_of_nonneg_left (refine_gap P.cd P.dg' P.gy P.yδ) P.first_pos.le
  have he : P.d-P.c < P.toLayout.first*((P.y-P.c)/(P.δ-P.c)-(P.y-P.d)/(P.δ-P.d)) := by
    linarith only [P.gain,ht,hg]
  field_simp at he
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr P.cd.le)
  linarith only [he]

theorem outer_lower : P.δ - P.c < P.toLayout.first := by
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr (P.dy.trans P.yδ).le)
  exact P.price.trans (mul_lt_mul_of_pos_left (sub_lt_sub_left P.dy _) P.first_pos)

theorem bound :
    (Real.sqrt (P.y - P.c) + Real.sqrt (P.y - P.d)) ^ 2 < P.toLayout.first := by
  have h₁ := Real.sq_sqrt (sub_nonneg.mpr P.cy.le)
  have h₂ := Real.sq_sqrt (sub_nonneg.mpr P.dy.le)
  have hs : (Real.sqrt (P.y-P.c)*Real.sqrt (P.y-P.d))^2 = (P.y-P.c)*(P.y-P.d) := by
    rw [mul_pow,h₁,h₂]
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr P.yδ.le)
  rw [add_sq,h₁,h₂]
  have he := sq_nonneg ((P.δ-P.y)-Real.sqrt (P.y-P.c)*Real.sqrt (P.y-P.d))
  rw [sub_sq,hs] at he
  linarith only [P.price,he]

end Data

end
end SPR.N8.Horizontal
