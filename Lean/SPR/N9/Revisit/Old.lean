import SPR.N9.Revisit.Block

/-!
# The early price does not exceed the unperturbed middle price
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

theorem cut_pos : 0 < C.cutPoint := C.zpos.trans_le (le_max_left _ _)
theorem cut_η : C.cutPoint < C.η := max_lt C.zη C.ρη
theorem zero_η : 0 < C.η := C.zpos.trans C.zη
theorem zero_u : 0 < C.u := C.zero_η.trans C.ηu
theorem zero_v : 0 < C.v := C.zero_u.trans C.uv
theorem zero_y : 0 < C.y := C.zero_v.trans C.vy

def oldRate (x : ℝ) := (x-C.η)*(C.O-x)/((x-C.cutPoint)*x)

theorem old_pos : 0 < C.oldRate C.v :=
  div_pos (mul_pos (sub_pos.mpr C.ηv) (sub_pos.mpr (C.vy.trans C.yO)))
    (mul_pos (sub_pos.mpr (C.cut_η.trans C.ηv)) C.zero_v)

theorem old_lt : C.oldRate C.u < C.oldRate C.v := by
  have h : C.v*C.y*(C.η+C.O-C.cutPoint) ≤ C.η*C.O*(C.v+C.y-C.cutPoint) := C.distance
  have h₁ := mul_pos (mul_pos C.zero_η (C.zero_y.trans C.yO))
    (mul_pos (sub_pos.mpr (C.cut_η.trans C.ηv)) (sub_pos.mpr (C.uv.trans C.vy)))
  have h₂ : C.u*C.v*(C.η+C.O-C.cutPoint) < C.η*C.O*(C.u+C.v-C.cutPoint) := by
    apply lt_of_mul_lt_mul_left _ C.zero_y.le
    linarith only [h₁,mul_le_mul_of_nonneg_left h C.zero_u.le]
  unfold oldRate
  rw [div_lt_div_iff₀ (mul_pos (sub_pos.mpr (C.cut_η.trans C.ηu)) C.zero_u)
    (mul_pos (sub_pos.mpr (C.cut_η.trans C.ηv)) C.zero_v)]
  linarith only [mul_lt_mul_of_pos_left h₂ (sub_pos.mpr C.uv)]

end Layout

end
end SPR.N9.Relocate
