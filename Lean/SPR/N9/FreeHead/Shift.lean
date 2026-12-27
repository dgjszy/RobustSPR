import SPR.N9.FreeHead.Joint

/-!
# One displacement controls both the early mass and the available late price
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

/-- Product of the two lengths divided by their sum. -/
def shiftLength := (C.v - C.z) * (C.z - C.ω) / (C.v - C.ω)

theorem shiftLength_pos : 0 < C.shiftLength :=
  div_pos (mul_pos (sub_pos.mpr C.zv) (sub_pos.mpr C.ωz))
    (sub_pos.mpr (C.ωz.trans C.zv))

theorem shift_exact :
    C.increase C.v = 1 + C.shiftLength * (1 / (C.z - C.α) - 1 / (C.z - C.ω)) := by
  have := sub_pos.mpr C.αz
  have := sub_pos.mpr C.ωz
  have := sub_pos.mpr (C.ωz.trans C.zv)
  unfold increase shiftLength
  field_simp
  ring

theorem shift_fee : 1 + C.shiftLength / (C.a - C.z) < C.increase C.v := by
  rw [C.shift_exact,div_eq_mul_one_div C.shiftLength]
  exact add_lt_add_right (mul_lt_mul_of_pos_left C.front.gain C.shiftLength_pos) _

theorem shift_paid :
    C.shiftLength / (C.η - C.z + C.shiftLength) < C.shiftLoss := by
  have hη := sub_pos.mpr C.zη
  have ht := C.shiftLength_pos
  have hm := one_pos.trans C.increase_gt
  have h := add_lt_add_right (div_lt_div_of_pos_left ht (sub_pos.mpr C.za)
    (sub_lt_sub_right C.aη C.z)) 1
  have hi := h.trans C.shift_fee
  unfold shiftLoss
  field_simp at hi ⊢
  linarith only [hi]

theorem risk_shift :
    (C.η - C.z + C.shiftLength) * C.lateRisk < C.ρ - C.z := by
  have hη := sub_pos.mpr C.zη
  have ha := sub_pos.mpr C.za
  have hm := one_pos.trans C.increase_gt
  have hb := (one_lt_div (sub_pos.mpr C.zb)).mpr
    (sub_lt_sub_right (C.bc.trans C.cπ) C.z)
  have h₁ := mul_lt_mul_of_pos_right
    (lt_mul_of_one_lt_right (div_pos hη ha) hb) C.lateRisk_pos
  have h₂ := h₁.trans C.risk_budget
  rw [shiftLoss,sub_sub_cancel] at h₂
  have h₃ := (lt_div_iff₀ hm).mp h₂
  have h₄ := (mul_lt_mul_of_pos_left C.shift_fee
    (mul_pos (div_pos hη ha) C.lateRisk_pos)).trans h₃
  have h₅ := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (sub_lt_sub_right C.aη C.z) C.shiftLength_pos) C.lateRisk_pos
  field_simp at h₄
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith only [h₄,h₅,mul_lt_mul_of_pos_left (sub_lt_sub_right C.aρ C.z) ha]


end SPR.N9.FreePin.Layout
end
