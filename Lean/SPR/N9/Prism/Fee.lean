import SPR.N9.Short.Width
import SPR.N8.Horizontal.Fees

/-!
# One terminal factor retained in the two prices
-/

namespace SPR.N9.Prism

noncomputable section

open Gain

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


theorem reserve {c d h w g y l r α β : ℝ} (hd : c < d) (hw : d < h)
    (hh : h < w) (hg : w < g) (hy : g < y) (hl : y < l) (hr : y < r)
    (hc : α = pair h l y c * pair g r y c / (w - c))
    (he : β = pair h l y d * pair g r y d / (w - d))
    (ha : 0 < α) (hv : α < β) : r - c < α := by
  have hm := hd.trans (hw.trans hh)
  have hn := hw.trans hh
  have hs := hn.trans hg
  have hu := hs.trans hy
  have hz := sub_pos.mpr (hd.trans hu)
  have hx := sub_pos.mpr (hd.trans (hu.trans hr))
  have hp := sub_pos.mpr hu
  have hi := sub_pos.mpr (hu.trans hr)
  have eq (t q : ℝ) (ht : t < w) (hq : q = pair h l y t * pair g r y t / (w-t)) :
      pair h l w t = q * ((y-t)^2/((g-t)*(r-t))) := by
    have := sub_pos.mpr ht
    have := sub_pos.mpr (ht.trans hg)
    have := sub_pos.mpr (ht.trans (hg.trans hy))
    have := sub_pos.mpr (ht.trans (hg.trans (hy.trans hr)))
    rw [hq]
    unfold pair
    field_simp
  have h₁ := drop hh (hg.trans (hy.trans hl)) hd hn
  rw [eq _ _ hm hc,eq _ _ hn he] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (refine_gap hd hs hy hr) ha.le
  have h₃ := mul_lt_mul_of_pos_right hv (div_pos (sq_pos_of_pos hp)
    (mul_pos (sub_pos.mpr hs) hi))
  have hh' : d-c < α*((y-c)/(r-c)-(y-d)/(r-d)) := by linarith only [h₁,h₂,h₃]
  field_simp at hh'
  apply lt_of_mul_lt_mul_right _ hi.le
  have hr' := mul_pos ha (sub_pos.mpr hu)
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hd).le
  linarith only [hh',mul_pos hr' (sub_pos.mpr hd)]

end
end SPR.N9.Prism

