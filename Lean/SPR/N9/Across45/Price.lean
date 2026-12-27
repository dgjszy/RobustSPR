import SPR.N9.Across45.OddWidth

/-!
# A scalar inequality on the whole interval, including empty windows
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

namespace Inside
variable {L} {t : ℝ} (I : L.Inside t)
include I

theorem comparison :
    (L.h-t)*(t-L.k)*(L.p-L.v)*(L.d-L.u)*(L.v-L.ξ)*(t-L.v) <
      (L.h-L.v)*(t-L.d)^2*(L.p-L.u)*(L.k-L.u)*(t+L.d-L.ξ-L.β) := by
  have he := mul_lt_mul_of_pos_left I.odd
    (mul_pos (mul_pos (sub_pos.mpr L.vh) (sub_pos.mpr I.dt))
      (mul_pos (sub_pos.mpr (L.uv.trans L.vp)) (sub_pos.mpr (L.uv.trans L.vk))))
  apply lt_of_mul_lt_mul_left _ I.one.le
  linear_combination I.clear + he

omit I in
theorem span (L : Layout) :
    (L.p-L.u)*(L.k-L.u)*(L.p-L.d) < (L.p-L.v)*(L.d-L.u)*(L.p-L.u) := by
  have := sub_pos.mpr (L.uv.trans L.vp)
  linear_combination (L.p-L.u)*L.reach

end Inside

/-- No assumption on the relative order of the two central roots. -/
theorem window {t : ℝ} (hd : L.d < t) (hh : t < L.h) :
    (L.h-t)*(t-L.k)*(L.p-L.d)*(t-L.v)*L.len <
      (L.h-L.v)*(t-L.d)^2*(L.p-L.u)*(t+L.d-2*L.u) := by
  have hv := L.vd.trans hd
  have dp := L.dx.trans (L.xy.trans (L.ym.trans L.mp))
  have h₀ := sub_pos.mpr L.vh
  have h₁ := sq_pos_of_pos (sub_pos.mpr hd)
  have h₂ := sub_pos.mpr (L.uv.trans L.vp)
  have h₃ : 0 < t+L.d-2*L.u := by linarith only [hd,L.vd,L.uv]
  rcases le_or_gt t L.k with hk|hk
  · have hl := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hh).le (sub_nonpos.mpr hk)
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hl (sub_pos.mpr dp).le)
        (sub_pos.mpr hv).le) L.dl.le) (by positivity)
  have hL := L.dl
  have I : L.Inside t := ⟨hk,hh⟩
  have hp := sub_pos.mpr dp
  have hm := sub_pos.mpr L.vp
  have he := sub_pos.mpr (L.uv.trans L.vd)
  have hx := sub_pos.mpr (L.ξu.trans L.uv)
  have hy : L.len*(t+L.d-L.ξ-L.β) ≤ (L.v-L.ξ)*(t+L.d-2*L.u) := by
    unfold len
    linarith only [mul_pos (sub_pos.mpr L.ξu) (show 0 < t+L.d-L.u-L.v by
      linarith only [hd,L.vd,L.uv]),mul_pos (sub_pos.mpr L.ui) (sub_pos.mpr L.uv),
      mul_pos (sub_pos.mpr L.iβ) (sub_pos.mpr L.uv)]
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos hm he) hx).le
  have ht : 0 < t+L.d-L.ξ-L.β := by linarith only [hd,L.vd,L.ξu,L.uv,L.βv]
  linear_combination
    (L.len*(L.p-L.d))*I.comparison +
    (L.len*(L.h-L.v)*(t-L.d)^2*(t+L.d-L.ξ-L.β))*Inside.span L +
    ((L.h-L.v)*(t-L.d)^2*(L.p-L.v)*(L.d-L.u)*(L.p-L.u))*hy

end
end SPR.N9.Across45.Layout
