import SPR.N9.FreeFloor.Odd

/-!
# Both lower prices and the retained part of the true odd gap
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def roomCost :=
  (C.n - C.K) / (C.k - C.z) + (C.n - C.K) / (C.k - C.ξ) * (1 + (C.n - C.k) / (C.k - C.z))

theorem roomCost_pos : 0 < C.roomCost := by
  have h := sub_pos.mpr (C.Kv.trans C.vn)
  have hz := sub_pos.mpr C.zk
  exact add_pos (div_pos h hz) (mul_pos (div_pos h (sub_pos.mpr (C.ξv.trans C.vk)))
    (add_pos one_pos (div_pos (sub_pos.mpr C.kn) hz)))

theorem roomCost_bound : (C.k - C.K) / (1 + C.roomCost) < C.oddRoom := by
  have h := sub_pos.mpr (C.Kv.trans C.vn)
  have hx := sub_pos.mpr (C.ξv.trans C.vk)
  have hz := sub_pos.mpr C.zk
  have hp := C.vpos.trans C.vk
  have he := sub_lt_self C.k C.zpos
  have hh := add_lt_add (div_lt_div_of_pos_left h hz he)
    (mul_lt_mul_of_pos_left (add_lt_add_right
      (div_lt_div_of_pos_left (sub_pos.mpr C.kn) hz he) 1) (div_pos h hx))
  have hl : C.oddGap < C.oddRoom * C.roomCost := by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hh C.room_pos)
    field_simp
    linarith only [C.odd_room_prefix]
  rw [div_lt_iff₀ (add_pos one_pos C.roomCost_pos)]
  linarith only [hl,show C.oddRoom = C.k - C.K - C.oddGap by rfl]

theorem floor_fifth : C.chartFloor < C.vPrice :=
  C.chartFloor_lt.trans C.common_fifth

theorem floor_sixth :
    C.chartFloor * (C.lateScale * (1 / (1 + C.oddPenalty)) * ((C.k - C.K) / (C.k - C.v))) <
      C.thirdCoeff := by
  have he := div_pos (sub_pos.mpr (C.Kv.trans C.vk)) (sub_pos.mpr C.vk)
  have hp := one_div_pos.mpr (add_pos one_pos C.oddPenalty_pos)
  refine lt_trans ?_ C.common_sixth
  exact mul_lt_mul C.chartFloor_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left C.oddPenalty_bound.le C.lateScale_pos.le) he.le)
    (mul_pos (mul_pos C.lateScale_pos hp) he) C.commonPrice_pos.le


end SPR.N9.FreePin.Layout
end
