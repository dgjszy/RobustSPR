import SPR.N9.FreeFloor.Both

/-!
# Three positive factors in the common price at the last point
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def evenFactor := (C.q - C.α) * (C.q - C.i) / ((C.q - C.ρ) * (C.q - C.π))

theorem evenFactor_pos : 0 < C.evenFactor :=
  div_pos (mul_pos (sub_pos.mpr (C.α_v.trans C.vq)) (sub_pos.mpr C.iq))
    (mul_pos (sub_pos.mpr (C.ρv.trans C.vq)) (sub_pos.mpr (C.πv.trans C.vq)))

theorem shapeFactor_price :
    C.shapeFactor * ((C.q - C.ξ) / (C.q - C.z)) < (C.upperShape C.q)⁻¹ := by
  have he := sub_pos.mpr (C.sv.trans C.vq)
  have hs : C.shapeFactor < (C.q - C.c) / (C.q - C.s) := by
    have h := div_lt_div_of_pos_left (sub_pos.mpr C.cs) he
      (sub_lt_sub_left (C.zc.trans C.cs) C.q)
    refine (add_lt_add_right h 1).trans_eq ?_
    field_simp
    ring
  have hx := div_lt_div_of_pos_left (sub_pos.mpr (C.ξv.trans C.vq))
    (sub_pos.mpr (C.rv.trans C.vq)) (sub_lt_sub_left C.zr C.q)
  refine (mul_lt_mul hs hx.le (div_pos (sub_pos.mpr (C.ξv.trans C.vq))
    (sub_pos.mpr C.zq)) (one_pos.trans (C.shapeFactor_gt.trans hs)).le).trans_eq ?_
  rw [upperShape,inv_div,div_mul_div_comm,mul_comm (C.q - C.s)]

theorem common_split :
    C.commonPrice = C.firstRatio C.v / C.firstRatio C.q*
      (C.upperShape C.q)⁻¹*C.evenFactor := by
  have := C.vpos.trans C.vq
  have := sub_pos.mpr (C.α_v.trans C.vq)
  have := sub_pos.mpr (C.Kv.trans C.vq)
  have := sub_pos.mpr (C.ρv.trans C.vq)
  have := sub_pos.mpr (C.πv.trans C.vq)
  have := C.upperShape_pos C.vq.le
  unfold commonPrice basePrice φ evenFactor
  have := C.vpos
  unfold firstRatio
  field_simp

theorem common_product :
    C.frontFactor * C.shapeFactor * ((C.q - C.ξ) / (C.q - C.z) * C.evenFactor) < C.commonPrice := by
  rw [C.common_split,← mul_assoc,mul_assoc C.frontFactor]
  have h := (lt_div_iff₀ (C.firstRatio_pos C.vq.le)).mpr C.front_read
  exact mul_lt_mul_of_pos_right (mul_lt_mul h C.shapeFactor_price.le
    (mul_pos (one_pos.trans C.shapeFactor_gt) (div_pos (sub_pos.mpr (C.ξv.trans C.vq))
      (sub_pos.mpr C.zq))) (C.frontFactor_pos.trans h).le) C.evenFactor_pos


end SPR.N9.FreePin.Layout
end
