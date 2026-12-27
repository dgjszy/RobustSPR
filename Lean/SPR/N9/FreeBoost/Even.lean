import SPR.N9.FreeSeventh.Affine

/-!
# A common factor at both contacts from the actual even gap
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def evenBonus := C.γ - C.k - C.evenGap
def payFactor := 1 + C.evenBonus / (C.N - C.v)

theorem bonus_eq : C.evenBonus = C.evenRoom + (C.Y - C.k) := by
  unfold evenBonus evenRoom
  ring

theorem evenBonus_pos : 0 < C.evenBonus := by
  rw [C.bonus_eq]
  exact add_pos C.evenRoom_pos (sub_pos.mpr C.kY)

theorem payFactor_gt : 1 < C.payFactor :=
  lt_add_of_pos_right _ (div_pos C.evenBonus_pos (sub_pos.mpr C.vN))

theorem payFactor_pos : 0 < C.payFactor := one_pos.trans C.payFactor_gt

theorem payFactor_eq :
    C.lateScale * C.payFactor = C.lateScale + C.fifthScale*
      (C.chord.C - C.normPt C.k - C.evenGap / C.lateUnit) := by
  have := C.lateUnit_pos
  have := sub_pos.mpr C.vN
  change _ = C.lateScale + C.fifthScale*
    (C.normPt C.γ - C.normPt C.k - C.evenGap / C.lateUnit)
  unfold payFactor lateScale evenBonus normPt
  field_simp
  ring

/-- The same extra factor can be retained at v and at x. -/
theorem even_factor {t : ℝ} (hl : C.v ≤ t) (hh : t < C.k) :
    C.payFactor * (C.k - t) * (C.N - t) < (C.Y - t) * C.evenTail t := by
  have hn := sub_pos.mpr (hh.trans (C.kn.trans C.nN))
  have hk := sub_pos.mpr hh
  have hy := sub_pos.mpr (hh.trans C.kY)
  have hp := sub_pos.mpr C.kY
  have hN := sub_pos.mpr (C.kn.trans C.nN)
  have he := mul_lt_mul_of_pos_left (C.even_charge (C.vpos.le.trans hl)) hy
  have ht : C.payFactor ≤ 1 + C.evenBonus / (C.N - t) :=
    add_le_add le_rfl (div_le_div_of_nonneg_left C.evenBonus_pos.le hn
      (sub_le_sub_left hl C.N))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hk.le) hn.le) ?_
  rw [C.bonus_eq,mul_right_comm _ (C.k - t) (C.N - t),add_mul,div_mul_cancel₀ _ hn.ne']
  linarith only [he,mul_pos hp hN,mul_pos hp C.evenRoom_pos]


end SPR.N9.FreePin.Layout
end
