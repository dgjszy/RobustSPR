import SPR.N9.FreeSeventh.Location
import SPR.N9.FreeInterior.Odd

/-!
# A lower bound for the same positive payment beyond n
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def yLength := (C.n - C.h) * (C.n - C.oddPivot) / (C.n - C.k) + (C.y - C.n)

theorem yLength_pos : 0 < C.yLength :=
  add_pos (div_pos (mul_pos (sub_pos.mpr C.hn) (sub_pos.mpr (C.oddPivot_lt.trans C.kn)))
    (sub_pos.mpr C.kn)) (sub_pos.mpr C.ny)

theorem yLength_lt :
    C.yLength * (C.y - C.k) < C.Φ C.y * (C.y - C.K) * (C.y - C.h) := by
  have hh := (lt_div_iff₀ (sub_pos.mpr C.ky)).mp
    (FreeSeventh.growth C.oddPivot_lt C.kh C.hn C.ny)
  rw [mul_comm (C.Φ C.y),C.pivot_eq C.vy.le]
  unfold yLength
  linarith only [hh,mul_pos (C.gapCost_pos C.vy.le) (sub_pos.mpr C.hy)]

theorem yLength_paid :
    C.yCost * C.yLength * (C.δ - C.y) < -C.endZ C.y := by
  have hk := sub_pos.mpr C.ky
  have hn := sub_pos.mpr C.ny
  have hd := sub_pos.mpr C.yδ
  have hg := sub_lt_sub_left C.γn C.y
  have he := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (mul_lt_mul C.yLength_lt hg.le hn
      ((mul_pos C.yLength_pos hk).trans C.yLength_lt).le) C.yCost_pos) hd
  have hf := mul_pos (mul_pos C.yCost_pos (mul_pos (mul_pos C.yLength_pos hk) hn)) hd
  have hl := he.trans (lt_mul_of_one_lt_right (hf.trans he) (C.lastRatio_gt C.yq))
  apply lt_of_mul_lt_mul_right _ (mul_pos hk hn).le
  rw [← mul_assoc (-C.endZ C.y) (C.y - C.k),C.seventh_value]
  unfold yCost at hl ⊢
  linarith only [hl]

theorem yMeasure_lt :
    C.scaleZ * (C.yCost * C.yLength * C.yLate) <
      -C.measureZ C.y / ((1 - C.chord.S * C.normPt C.y) * (1 - C.chord.T * C.normPt C.y)) := by
  have he := mul_lt_mul_of_pos_left C.yLate_lt (mul_pos C.yCost_pos C.yLength_pos)
  have hh := mul_lt_mul_of_pos_left (he.trans C.yLength_paid) C.scaleZ_pos
  rw [lt_div_iff₀ (mul_pos C.y_s C.y_t),C.measure_eq]
  linarith only [hh]


end SPR.N9.FreePin.Layout
end
