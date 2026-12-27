import SPR.N9.SplitGain.Order
import SPR.N9.SplitGain.Poles

/-!
# Two readings transported from the actual central pair
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


private theorem convex {r a e f g : ℝ} (hr : 0 < r) (ha : 0 < a) (h : r + a ≤ e)
    (he : e < f) (hf : f < g) : step f g r + step f g a < step f g 0 + step f g e := by
  have hr' := (lt_add_of_pos_right r ha).trans_le (h.trans he.le)
  have ha' := (lt_add_of_pos_left a hr).trans_le (h.trans he.le)
  have fp := hr.trans hr'
  have gp := fp.trans hf
  have hx := sub_pos.mpr he
  have hy := sub_pos.mpr (he.trans hf)
  have h₁ := sub_pos.mpr hr'
  have h₂ := sub_pos.mpr ha'
  have h₃ := sub_pos.mpr (hr'.trans hf)
  have h₄ := sub_pos.mpr (ha'.trans hf)
  simp only [step, sub_zero, ← change_mul h₁.ne' h₃.ne' h₂.ne' h₄.ne',
    ← change_mul fp.ne' gp.ne' hx.ne' hy.ne']
  apply change_lt (mul_pos h₁ h₂) (mul_pos h₃ h₄) (mul_pos fp hx) (mul_pos gp hy)
  have hc := mul_pos (sub_pos.mpr hf) (add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_pos fp gp).le (sub_nonneg.mpr h))
    (mul_pos (mul_pos hr ha) (add_pos hx gp)))
  linarith only [hc]

theorem tilted : tilt L.c L.r L.s L.v L.d L.h < tilt L.c L.r L.s L.v L.d L.k := by
  apply transfer L.rp.le L.rc L.cs L.sv L.vd L.df L.fk L.kg L.gh
  have hh := L.down
  rw [gain] at hh
  linarith! only [hh,step_left L.fg L.αη (L.ηv.trans L.vf),step_left L.fg L.iv L.vf]

theorem tilt_zero (hh : L.r + L.α ≤ L.η) :
    tilt L.c 0 L.s L.v L.d L.h < tilt L.c 0 L.s L.v L.d L.k := by
  apply transfer le_rfl (L.rp.trans L.rc) L.cs L.sv L.vd L.df L.fk L.kg L.gh
  have ht := L.down
  rw [gain] at ht
  linarith! only [ht,convex L.rp L.αp hh (L.ηv.trans L.vf) L.fg,step_left L.fg L.iv L.vf]

end Frame

end
end SPR.N9.SplitGain

