import SPR.N9.Span45.Reprice

/-!
# The two true widths pay for the same comparison at each interior point
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

namespace Inside
variable {L} {t : ℝ} (I : L.Inside t)
include I

theorem full_clear :
    L.fee * L.H₁.eval t * (L.h-t) * (t-L.k) * (L.p-L.v) * (L.d-L.u) * (L.v-L.ξ) * (t-L.β) <
      L.H.eval t * (L.h-L.v) * (t-L.d) * (L.p-L.u) * (L.k-L.u) * (t-L.ξ) * (t-L.β) := by
  have h := I.full_price
  have h₀ := I.one
  have h₁ := I.heval
  have h₂ := sub_pos.mpr I.hi
  have h₃ := sub_pos.mpr I.lo
  have h₄ := sub_pos.mpr L.vp
  have h₅ := sub_pos.mpr (L.uv.trans L.vd)
  have h₆ := sub_pos.mpr (L.ξu.trans L.uv)
  have h₇ := L.fee_pos
  have h₈ := sub_pos.mpr L.vh
  have h₉ := sub_pos.mpr I.dt
  have ha := sub_pos.mpr (L.uv.trans L.vp)
  have hb := sub_pos.mpr (L.uv.trans L.vk)
  have hc := sub_pos.mpr ((L.ξu.trans L.uv).trans I.vt)
  have hd := sub_pos.mpr (L.βv.trans I.vt)
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  linarith only [h]

theorem paid :
    L.fee*(L.h-t)*(t-L.k)*(L.p-L.v)*(L.d-L.u)*(L.v-L.ξ)*(t-L.β) <
      (L.h-L.v)*(t-L.d)^2*(L.p-L.u)*(L.k-L.u)*(t+L.d-L.ξ-L.β) := by
  have he := mul_lt_mul_of_pos_left I.odd
    (mul_pos (mul_pos (sub_pos.mpr L.vh) (sub_pos.mpr I.dt))
      (mul_pos (sub_pos.mpr (L.uv.trans L.vp)) (sub_pos.mpr (L.uv.trans L.vk))))
  apply lt_of_mul_lt_mul_left _ I.one.le
  linear_combination I.full_clear + he
end Inside

end
end SPR.N9.Across45.Layout
