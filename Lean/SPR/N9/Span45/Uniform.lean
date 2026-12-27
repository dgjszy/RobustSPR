import SPR.N9.Span45.FullWindow

/-!
# A uniform rational estimate on the open gap, with the actual capital
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

theorem fee_cap :
    L.fee*(1+L.right L.d) < (1+L.right L.k)*(1+L.right L.p) := by
  have h := L.fee_budget
  have h₁ : L.gain L.β < L.gain L.i := step_middle L.ui L.iβ L.βv
  have hz : L.gain L.z < 0 := step_neg L.uv L.vz
  rw [L.rstep L.vd,L.rstep L.vk,L.rstep L.vp] at h
  have ha := add_pos one_pos (L.rplus L.vd)
  have hb := add_pos one_pos (L.rplus L.vk)
  have hc := add_pos one_pos (L.rplus L.vp)
  apply (Real.log_lt_log_iff (mul_pos L.fee_pos ha) (mul_pos hb hc)).mp
  rw [Real.log_mul L.fee_pos.ne' ha.ne',Real.log_mul hb.ne' hc.ne']
  linarith only [h,h₁,hz]

namespace Inside
variable {L} {t : ℝ} (I : L.Inside t)
include I

theorem relative :
    L.len*(L.d-L.v)*(t+L.d-L.ξ-L.β) <
      (L.v-L.ξ)*(t-L.β)*((L.d-L.u)+(L.d-L.v)) := by
  have hd := sub_pos.mpr L.vd
  have hb := sub_pos.mpr (L.βv.trans I.vt)
  have hx := sub_pos.mpr (L.ξu.trans L.uv)
  have hr := sub_pos.mpr (L.uv.trans L.vd)
  have ha : L.len < L.v-L.ξ := sub_lt_sub_left L.ξu _
  have hz : L.len*(L.d-L.ξ) < (L.v-L.ξ)*(L.d-L.u) := by
    unfold len
    linarith only [mul_pos hd (sub_pos.mpr L.ξu)]
  have hm := sub_lt_sub I.dt L.βv
  linarith only [mul_lt_mul_of_pos_right ha (mul_pos hd hb),
    mul_lt_mul_of_pos_left hz hd,mul_lt_mul_of_pos_left hm (mul_pos hx hr)]

theorem uniform :
    L.fee*(L.h-t)*(t-L.k)*(L.p-L.v)*(L.d-L.u)*L.len*(L.d-L.v) <
    (L.h-L.v)*(t-L.d)^2*(L.p-L.u)*(L.k-L.u)*((L.d-L.u)+(L.d-L.v)) := by
  apply lt_of_mul_lt_mul_left _ (mul_pos (sub_pos.mpr (L.ξu.trans L.uv))
    (sub_pos.mpr (L.βv.trans I.vt))).le
  have h₁ := mul_lt_mul_of_pos_right I.paid (mul_pos L.dl (sub_pos.mpr L.vd))
  have h₂ := mul_lt_mul_of_pos_left I.relative
    (mul_pos (mul_pos (mul_pos (sub_pos.mpr L.vh) (sq_pos_of_pos (sub_pos.mpr I.dt)))
      (sub_pos.mpr (L.uv.trans L.vp))) (sub_pos.mpr (L.uv.trans L.vk)))
  linarith only [h₁,h₂]
end Inside

end
end SPR.N9.Across45.Layout
