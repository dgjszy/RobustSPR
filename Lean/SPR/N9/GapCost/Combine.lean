import SPR.N9.GapCost.Physical
import SPR.N9.ThirdCost.Physical

/-!
# Removing the lower root and the earlier contact simultaneously
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open SPR.N8 Terminal Terminal.Frame GapRatio
variable (C : Layout)

def paidMass := (C.r - C.z) * (C.s - C.z) / ((C.c - C.z) * (C.η - C.z))

private theorem shifted_cost {H D Y V U P : ℝ} (ha : 0 < H) (hb : 0 < Y) (hc : 0 < D)
    (hv : V < D)
    (he : Real.sqrt 3 / 2 * U * ((H - V) / H) * ((Y - V) / Y) < P * ((D - V) / D)) :
    Real.sqrt 3 / 2 * (U * ((H - V) * (Y - V) / (D - V))) * D < P * H * Y := by
  have hd := sub_pos.mpr hv
  field_simp at he ⊢
  linarith only [he]

theorem actual_price {L : Twin.Pair} (h : (C.moved L).Live) :
    Real.sqrt 3 / 2 * (C.pairGain * C.pairCost) * (C.d - C.z) <
      C.paidMass * (C.h - C.z) * (C.Y - C.z) := by
  have he := (C.realFifth L).retain h (Room115.odd_free C L).first_budget
  have hz := C.zr.trans (C.early_order.1.trans (C.strictCS.trans C.strictSD))
  have hv := sub_lt_sub_right C.vd C.z
  have hr (t : ℝ) : (t - C.z) - (C.v - C.z) = t - C.v := sub_sub_sub_cancel_right _ _ _
  have hh := sub_pos.mpr (hz.trans (C.dx.trans (C.xk.trans C.kh)))
  have hy := sub_pos.mpr (hz.trans (C.dx.trans (C.xk.trans C.kY)))
  have hp := shifted_cost (U := C.pairGain) (P := C.paidMass) hh hy (sub_pos.mpr hz) hv
  simp only [hr] at hp
  unfold pairCost tail
  apply hp
  simp only [Twelve.Frame.Fifth.headFloor,Twelve.Frame.Fifth.fraction,Twelve.Frame.Fifth.amp,
    Twelve.Frame.mass,realFifth,moved,sub_sub_sub_cancel_right,pairGain,GapCost.gain,
    paidMass] at he ⊢
  exact he

/-- No earlier pin, first lower odd root, or second lower odd root
appears in the distances on either side. -/
theorem price_without_lower {L : Twin.Pair} (h : (C.moved L).Live) :
    Real.sqrt 3 / 2 * (C.pairCost - C.pairRebate) * (C.d - C.z) <
      C.paidMass * (C.h - C.z) * (C.Y - C.z) := by
  have hz := C.zr.trans (C.early_order.1.trans (C.strictCS.trans C.strictSD))
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left C.gain_bill
    (by positivity : 0 < Real.sqrt 3 / 2)) (sub_pos.mpr hz)).trans (C.actual_price h)

end
end SPR.N9.FreePin.Layout
