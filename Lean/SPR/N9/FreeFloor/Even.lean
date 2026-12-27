import SPR.N9.FreeFloor.Split

/-!
# The two independent lower bounds for the same positive even factor
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def evenTax := C.evenGap + C.evenProduct / (C.q - C.α)
def evenDiscount := (C.q - C.v) / (C.q - C.v + C.evenTax)
def chartFloor :=
  C.frontFactor * C.shapeFactor*
    max ((C.q - C.v) / (C.q - C.z)) ((C.q - C.ξ) / (C.q - C.z) * C.evenDiscount)

theorem evenTax_pos : 0 < C.evenTax :=
  add_pos C.evenGap_pos (div_pos C.evenProduct_pos (sub_pos.mpr (C.α_v.trans C.vq)))

theorem evenTax_eq :
    (C.q - C.α) * (C.q - C.i + C.evenTax) = (C.q - C.ρ) * (C.q - C.π) := by
  have ha := sub_pos.mpr (C.α_v.trans C.vq)
  unfold evenTax evenGap evenProduct
  field_simp
  ring

theorem evenFactor_gt : C.evenDiscount < C.evenFactor := by
  have h₁ := add_pos (sub_pos.mpr C.vq) C.evenTax_pos
  have h₂ := add_pos (sub_pos.mpr C.iq) C.evenTax_pos
  rw [evenFactor,← C.evenTax_eq,mul_div_mul_left _ _ (sub_pos.mpr (C.α_v.trans C.vq)).ne',
    evenDiscount,div_lt_div_iff₀ h₁ h₂]
  linarith only [mul_pos C.evenTax_pos (sub_pos.mpr C.iv)]

theorem evenFactor_aux :
    (C.q - C.v) / (C.q - C.ξ) < C.evenFactor := by
  have hq := sub_pos.mpr (C.πv.trans C.vq)
  have hu := div_lt_div₀ (sub_lt_sub_left C.iv C.q) (sub_le_sub_left C.ξπ.le _)
    (sub_pos.mpr C.iq).le hq
  rw [evenFactor,← div_mul_div_comm]
  exact hu.trans (lt_mul_of_one_lt_left (div_pos (sub_pos.mpr C.iq) hq)
    ((one_lt_div (sub_pos.mpr (C.ρv.trans C.vq))).mpr (sub_lt_sub_left C.αρ C.q)))

theorem chartFloor_pos : 0 < C.chartFloor :=
  mul_pos (mul_pos C.frontFactor_pos (one_pos.trans C.shapeFactor_gt))
    (lt_max_of_lt_left (div_pos (sub_pos.mpr C.vq) (sub_pos.mpr C.zq)))

theorem chartFloor_lt : C.chartFloor < C.commonPrice := by
  refine lt_trans ?_ C.common_product
  apply mul_lt_mul_of_pos_left _ (mul_pos C.frontFactor_pos (one_pos.trans C.shapeFactor_gt))
  have hp := div_pos (sub_pos.mpr (C.ξv.trans C.vq)) (sub_pos.mpr C.zq)
  refine max_lt ?_ (mul_lt_mul_of_pos_left C.evenFactor_gt hp)
  have h := mul_lt_mul_of_pos_left C.evenFactor_aux hp
  rw [mul_comm _ ((C.q - C.v) / (C.q - C.ξ)),div_mul_div_cancel₀ (sub_pos.mpr (C.ξv.trans C.vq)).ne'] at h
  exact h


end SPR.N9.FreePin.Layout
end
