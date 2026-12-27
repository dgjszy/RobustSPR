import SPR.N9.DoubleFour.Contact
import SPR.N9.DoubleFour.Transfer
import SPR.N9.DoubleFour.Normal

/-!
# Using both late pairs in the ratio of the affine factor
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Gain DoubleFour

noncomputable section

variable (L : Layout 5)


private theorem pay_pair {c d h y l : ℝ} (hc : c < d) (hd : d < h) (hh : h < y)
    (hl : y < l) :
    changeLog (pair h l y c) (pair h l y d) = step c d h + step c d l - step c d y := by
  have h₁ := sub_pos.mpr hd
  have h₂ := sub_pos.mpr (hc.trans hd)
  have h₃ := sub_pos.mpr (hd.trans hh)
  have h₄ := sub_pos.mpr (hc.trans (hd.trans hh))
  have h₅ := sub_pos.mpr (hd.trans (hh.trans hl))
  have h₆ := sub_pos.mpr (hc.trans (hd.trans (hh.trans hl)))
  rw [Gain.pair,Gain.pair,DoubleFour.log_div (mul_pos h₂ h₆) (mul_pos h₁ h₅) h₄ h₃,
    change_mul h₂.ne' h₁.ne' h₆.ne' h₅.ne',right_step,right_step,right_step]

theorem first_payment :
    changeLog (L.line L.c) (L.line L.d) + step L.c L.d L.y <
      step L.c L.d L.z + step L.c L.d L.ζ := by
  have h := change_lt (L.line_pos L.cp) (L.line_pos L.dp) L.pay_c L.pay_d
    (by rw [mul_comm (L.pay L.d)]; exact L.pay_lines)
  have h₁ := pair_pos (L.cd.trans L.dh) L.hy L.yl
  have h₂ := pair_pos L.dh L.hy L.yl
  have h₃ := pair_pos L.cγ L.γy L.yζ
  have h₄ := pair_pos L.dγ L.γy L.yζ
  rw [pay,pay,DoubleFour.log_div (mul_pos h₁ h₃) (mul_pos h₂ h₄)
    (sub_pos.mpr L.cx₅) (sub_pos.mpr L.dx),change_mul h₁.ne' h₂.ne' h₃.ne' h₄.ne',
    pay_pair L.cd L.dh L.hy L.yl,pay_pair L.cd L.dγ L.γy L.yζ,right_step] at h
  linarith only [h,step_right L.cd L.dh L.hx,step_right L.cd L.dl L.lz,
    step_right L.cd L.dγ L.γy]

theorem payment {f g : ℝ} (hd : L.d < f) (hfg : f < g) (hg : g < L.y) :
    changeLog (L.line f) (L.line g) + step f g L.y < step f g L.z + step f g L.ζ :=
  transfer L.lower_pos.le L.intercept_pos L.cp L.cd hd hfg hg
    (L.yj.trans L.cz₅) L.yζ L.first_payment


end
end SPR.N9.Crown.Layout


