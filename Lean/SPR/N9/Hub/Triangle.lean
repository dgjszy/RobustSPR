import SPR.N9.Mirror.Charts
import SPR.N9.Normal.Reverse
import SPR.N9.Normal.Chords

/-!
# Only three terms of the central chord need to be inverted
-/

namespace SPR.N9.Hub

noncomputable section


open Ratio Normal

/-- A long left product forces a comparison of three log distances. -/
theorem triple_step {r i s x y : ℝ} (hr : r < s) (hi : i < s) (hs : s < x) (hy : x < y)
    (hp : (x - s) * (y - s) ≤ (s - r) * (s - i)) :
    step x y r + step x y i ≤ step x y s := by
  have h₁ := sub_pos.mpr (hr.trans hs)
  have h₂ := sub_pos.mpr (hi.trans hs)
  have h₃ := sub_pos.mpr hs
  have h₄ := sub_pos.mpr (hr.trans (hs.trans hy))
  have h₅ := sub_pos.mpr (hi.trans (hs.trans hy))
  have h₆ := sub_pos.mpr (hs.trans hy)
  have he : (y-r)*(y-i)*(x-s) ≤ (x-r)*(x-i)*(y-s) := by
    linarith only [mul_le_mul_of_nonneg_left hp (sub_pos.mpr hy).le]
  have hh := Real.log_le_log (mul_pos (mul_pos h₄ h₅) h₃) he
  rw [Real.log_mul (mul_pos h₄ h₅).ne' h₃.ne',Real.log_mul (mul_pos h₁ h₂).ne' h₆.ne',
    Real.log_mul h₄.ne' h₅.ne',Real.log_mul h₁.ne' h₂.ne'] at hh
  unfold step changeLog
  linarith only [hh]

theorem shift_step {r i s x y : ℝ} (hx : 0 < x) (hy : x < y) (hs : y < s)
    (hr : s < r) (hi : s < i)
    (h : step y⁻¹ x⁻¹ r⁻¹ + step y⁻¹ x⁻¹ i⁻¹ ≤ step y⁻¹ x⁻¹ s⁻¹) :
    step x y 0 + step x y s ≤ step x y r + step x y i := by
  have hp := hx.trans hy
  have hq := hp.trans hs
  rw [Mirror.inverse_step hx hp (hq.trans hr) (hy.trans (hs.trans hr)).ne (hs.trans hr).ne,
    Mirror.inverse_step hx hp (hq.trans hi) (hy.trans (hs.trans hi)).ne (hs.trans hi).ne,
    Mirror.inverse_step hx hp hq (hy.trans hs).ne hs.ne] at h
  linarith only [h]

variable {D : Data} (h : D.Valid) (x : Pin D 4 false) (y : Pin D 4 true)
include h

theorem conflict
    (hl : step x.t y.t (D.w 3) + step x.t y.t (D.z false false 1) ≤ step x.t y.t (D.w 4))
    (hr : step y.t⁻¹ x.t⁻¹ (D.w 6)⁻¹ + step y.t⁻¹ x.t⁻¹ (D.z true false 2)⁻¹ ≤
      step y.t⁻¹ x.t⁻¹ (D.w 5)⁻¹) : False := by
  have hm := x.balance y h false false (by decide) (by decide)
  rw [x.weak_growth y h false,x.weak_growth y h true,
    x.edge_growth y h false false (by decide),x.edge_growth y h true false (by decide)] at hm
  have ha := x.before true false 1 (by decide) (by decide)
  have hb := h.bands true false false false 1 2 (by decide)
  have hc := y.after false false 2 (by decide) (by decide)
  have xy := ha.trans (hb.trans hc)
  have hd := step_middle ha hb hc
  have he := step_left xy (h.mono 1 2 (by decide) (by decide) (by decide))
    (x.left 2 (by decide) (by decide))
  have hf := step_left xy (h.bands false false true false 0 0 (by decide))
    (x.after true false 0 (by decide) (by decide))
  have hg := step_right xy (y.right 7 (by decide) (by decide))
    (h.mono 7 8 (by decide) (by decide) (by decide))
  have hh := step_right xy (y.before false false 3 (by decide) (by decide))
    (h.bands false false true false 3 3 (by decide))
  have ht := shift_step x.pos xy (y.right 5 (by decide) (by decide))
    (h.mono 5 6 (by decide) (by decide) (by decide))
    (h.before true false 2 5 (by decide) (by decide) (by decide) (by decide)) hr
  linarith! only [ht,hl,hm,hd,he,hf,hg,hh,step_pos xy x.pos]

end
end SPR.N9.Hub

