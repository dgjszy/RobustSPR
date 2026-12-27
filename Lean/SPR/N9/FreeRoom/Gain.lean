import SPR.N9.FreeRoom.Shift

/-!
# Retaining the same displacement in all three lower prices
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def shiftFactor := (C.v - C.z) / (C.v - C.z + C.ω)

theorem shiftFactor_pos : 0 < C.shiftFactor :=
  div_pos (sub_pos.mpr C.zv) (add_pos (sub_pos.mpr C.zv) C.origin)

theorem shiftFactor_lt : C.shiftFactor < (C.v - C.ω) / C.v := by
  rw [shiftFactor,div_lt_div_iff₀ (add_pos (sub_pos.mpr C.zv) C.origin) C.vpos]
  linarith only [mul_pos C.origin (sub_pos.mpr C.ωz)]

theorem gain_gap :
    (1 + C.oddGap / (C.i - C.z)) * C.shiftFactor < C.coreGain := by
  have hi := sub_pos.mpr C.zi
  rw [← div_self hi.ne']
  rw [← add_div]
  refine lt_trans ?_ C.core_floor
  exact mul_lt_mul_of_pos_left C.shiftFactor_lt (div_pos (add_pos hi C.oddGap_pos) hi)

theorem gain_odd :
    (1 + C.ω * (C.ξ - C.z) / (C.v - C.z) ^ 2) * C.shiftFactor < C.coreGain := by
  have hv := sub_pos.mpr C.zv
  have he := mul_lt_mul_of_pos_right C.ω_floor hv
  have h := mul_lt_mul_of_pos_left (sub_lt_sub_right C.iv C.z)
    (mul_pos C.origin (sub_pos.mpr C.zξ))
  refine lt_trans ?_ C.gain_gap
  apply mul_lt_mul_of_pos_right _ C.shiftFactor_pos
  apply add_lt_add_right
  rw [div_lt_div_iff₀ (pow_pos hv 2) (sub_pos.mpr C.zi)]
  linarith only [he,h]

theorem gain_late :
    C.shortRatio * ((C.n - C.z) / (C.i - C.z)) * C.shiftFactor < C.coreGain := by
  have hp := mul_pos C.shortRatio_pos
    (div_pos (sub_pos.mpr (C.zk.trans C.kn)) (sub_pos.mpr C.zi))
  exact mul_lt_mul C.short_gain C.shiftFactor_lt.le C.shiftFactor_pos (hp.trans C.short_gain).le


end SPR.N9.FreePin.Layout
end
