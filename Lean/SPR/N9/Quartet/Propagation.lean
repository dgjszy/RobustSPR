import SPR.N9.Quartet.MainTerm

/-!
# Finite differences replace the differential inequality for the cost
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} (I : Plot L)

private theorem partial_cost {x y l w W : ℝ} (h : x < y) (hl : y < l)
    (hw : 2 * (l - x) < w - x) (hW : w < W) :
    (l - y) * (1 / (w - y) - 1 / (W - y)) < (l - x) * (1 / (w - x) - 1 / (W - x)) := by
  have ha : l < w := by linarith only [h,hl,hw]
  have hb := hl.trans ha
  have ht := sub_pos.mpr (h.trans hl)
  have hv := sub_pos.mpr (h.trans hb)
  have hz := sub_pos.mpr hb
  have hi := sub_pos.mpr (h.trans (hb.trans hW))
  have hj := sub_pos.mpr (hb.trans hW)
  have hh : 0 < (w - x) * (W - x) - (l - x) * (w + W - 2 * x) + (l - x) * (y - x) := by
    have hh' : 2 * (l - x) < W - x := hw.trans (sub_lt_sub_right hW x)
    linarith only [mul_lt_mul_of_pos_right hw hi,mul_lt_mul_of_pos_right hh' hv,
      mul_pos ht (sub_pos.mpr h)]
  field_simp
  linarith only [mul_pos (mul_pos (sub_pos.mpr hW) (sub_pos.mpr h)) hh]

theorem increase {x y : ℝ} (hx : L.v ≤ x) (hy : x < y) (hl : y < L.l) :
    (L.l - x) * I.slope x < (L.l - y) * I.slope y := by
  have hp := L.vpos.trans_le hx
  have hq := hp.trans hy
  have h := I.far
  have hf : 2 * (L.l - x) < L.w - x := by linarith only [h,hx]
  have he := partial_cost hy hl hf I.wW
  have h₁ := sub_pos.mpr hl
  have h₂ := sub_pos.mpr (hy.trans hl)
  have ht : (L.l - y) * (I.g / (y * (y + I.g))) < (L.l - x) * (I.g / (x * (x + I.g))) := by
    have hg := I.gp
    have hu : x * (x + I.g) ≤ y * (y + I.g) := by gcongr
    rw [←mul_div_assoc,←mul_div_assoc]
    exact (div_le_div_of_nonneg_left (mul_pos h₁ hg).le (by positivity) hu).trans_lt
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (sub_lt_sub_left hy L.l) hg)
        (by positivity))
  rw [slope,slope,mul_sub,mul_sub,mul_one_div,mul_one_div,div_self h₁.ne',div_self h₂.ne']
  unfold debt
  linarith only [he,ht]

theorem low : 0 < I.slope L.v := lt_trans
  (add_pos (add_pos I.gpos (one_div_pos.mpr (sub_pos.mpr (L.vp.trans I.pW))))
    (one_div_pos.mpr (sub_pos.mpr (L.vp.trans I.pZ)))) I.entry

theorem step {x y : ℝ} (hx : L.v ≤ x) (hy : x < y) (hl : y < L.l)
    (hs : 0 < I.slope x) : I.slope x * (1 + (y - x) * I.slope y) < I.slope y := by
  have ht : I.slope x * (L.l - x) < 1 := by
    rw [slope,sub_mul,one_div_mul_cancel (sub_pos.mpr (hy.trans hl)).ne']
    exact sub_lt_self _ (mul_pos (I.debt_pos (L.vpos.trans_le hx)
      ((hy.trans hl).trans L.lw)) (sub_pos.mpr (hy.trans hl)))
  have hh := I.increase hx hy hl
  have hg := pos_of_mul_pos_right ((mul_pos (sub_pos.mpr (hy.trans hl)) hs).trans hh)
    (sub_pos.mpr hl).le
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (hy.trans hl)).le
  linarith only [hh,mul_lt_mul_of_pos_right ht (mul_pos (sub_pos.mpr hy) hg)]

end Plot

end
end SPR.N9.Quartet

