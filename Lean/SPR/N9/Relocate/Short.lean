import SPR.N9.Relocate.Extract

/-!
# The compulsory short product of the two gaps
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

/-- The gap on the short side uses the actual larger root or contact. -/
theorem short :
    (C.v-C.η)*(C.y-C.η) < C.η*(C.η-max C.z C.ρ) := by
  have e := C.distance
  have hm := max_lt C.zη C.ρη
  have h := mul_pos (mul_pos (lt_trans C.zpos (lt_trans C.zη C.ηv))
    (C.zpos.trans (C.zη.trans (C.ηv.trans C.vy)))) (sub_pos.mpr hm)
  apply lt_of_mul_lt_mul_left _ (C.zpos.trans (C.zη.trans (C.ηv.trans (C.vy.trans C.yO)))).le
  linarith only [h,e]

theorem half : C.v < 2*C.η := by
  have hp := C.zpos.trans C.zη
  by_contra! h
  have he := mul_le_mul (show C.η ≤ C.v-C.η by linarith only [h])
    (show C.η-max C.z C.ρ ≤ C.y-C.η by
      linarith only [h,C.vy,C.zpos,le_max_left C.z C.ρ])
    (sub_nonneg.mpr (max_lt C.zη C.ρη).le) (sub_pos.mpr C.ηv).le
  exact C.short.not_ge he

end Layout

end
end SPR.N9.Relocate
