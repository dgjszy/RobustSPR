import SPR.N9.Across45.Bridge

/-!
# Remove all logarithms from the two physical readings
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

namespace Inside
variable {L} {t : ℝ} (I : L.Inside t)
include I

theorem clear :
    L.H₁.eval t * (L.h-t) * (t-L.k) * (L.p-L.v) * (L.d-L.u) * (L.v-L.ξ) * (t-L.v) <
      L.H.eval t * (L.h-L.v) * (t-L.d) * (L.p-L.u) * (L.k-L.u) * (t-L.ξ) * (t-L.β) := by
  have h := I.priced
  have h₀ := I.one
  have h₁ := I.heval
  have h₂ := sub_pos.mpr I.hi
  have h₃ := sub_pos.mpr I.lo
  have h₄ := sub_pos.mpr L.vp
  have h₅ := sub_pos.mpr (L.uv.trans L.vd)
  have h₆ := sub_pos.mpr (L.ξu.trans L.uv)
  have h₇ := sub_pos.mpr I.vt
  have h₈ := sub_pos.mpr L.vh
  have h₉ := sub_pos.mpr I.dt
  have ha := sub_pos.mpr (L.uv.trans L.vp)
  have hb := sub_pos.mpr (L.uv.trans L.vk)
  have hc := sub_pos.mpr ((L.ξu.trans L.uv).trans I.vt)
  have hd := sub_pos.mpr (L.βv.trans I.vt)
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  linarith only [h]
end Inside

end
end SPR.N9.Across45.Layout
