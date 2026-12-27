import SPR.N9.FreeLoss.Two

/-!
# One actual price can be used in the two middle rows
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def commonPrice := C.basePrice * ((C.q - C.i) / (C.q - C.K))

theorem commonPrice_pos : 0 < C.commonPrice :=
  mul_pos C.basePrice_pos (div_pos (sub_pos.mpr C.iq) (sub_pos.mpr (C.Kv.trans C.vq)))

theorem change_scale {t : ℝ} (ht : C.v ≤ t) (hq : t < C.q) :
    (C.q - C.i) / (C.q - C.K) < (t - C.i) / (t - C.K) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (C.Kv.trans C.vq)) (sub_pos.mpr (C.Kv.trans_le ht))]
  linarith only [mul_pos (sub_pos.mpr C.iK) (sub_pos.mpr hq)]

theorem common_fifth : C.commonPrice < C.vPrice := by
  apply mul_lt_mul_of_pos_left _ C.basePrice_pos
  have hv := div_pos (sub_pos.mpr C.iv) (sub_pos.mpr C.Kv)
  exact (C.change_scale le_rfl C.vq).trans (lt_mul_of_one_lt_left hv C.rawShape_gt)

theorem common_sixth :
    C.commonPrice * (C.lateScale * C.Φ C.k * ((C.k - C.K) / (C.k - C.v))) < C.thirdCoeff := by
  have hc := mul_lt_mul_of_pos_right (C.change_scale C.vk.le C.kq)
    (div_pos (sub_pos.mpr (C.Kv.trans C.vk)) (sub_pos.mpr C.vk))
  rw [div_mul_div_cancel₀ (sub_pos.mpr (C.Kv.trans C.vk)).ne'] at hc
  have hh := mul_lt_mul_of_pos_left hc
    (mul_pos C.basePrice_pos (mul_pos C.lateScale_pos (C.Φ_pos C.vk.le)))
  unfold commonPrice thirdCoeff sixthPrize
  linarith only [hh]

def frontFactor := 1 - C.firstLoss C.v
def shapeFactor := 1 + (C.s - C.c) / (C.q - C.z)

theorem frontFactor_pos : 0 < C.frontFactor := by
  apply sub_pos.mpr
  rw [firstLoss,div_lt_one (mul_pos (sub_pos.mpr C.zq) C.vpos)]
  linarith only [mul_pos (C.vpos.trans C.vq) (sub_pos.mpr C.zv)]

theorem shapeFactor_gt : 1 < C.shapeFactor :=
  lt_add_of_pos_right _ (div_pos (sub_pos.mpr C.cs) (sub_pos.mpr C.zq))

theorem front_read : C.frontFactor * C.firstRatio C.q < C.firstRatio C.v := by
  have hh := C.firstRatio_loss le_rfl C.vq
  rw [relDist,div_self (sub_pos.mpr C.vq).ne',mul_one] at hh
  unfold frontFactor
  linarith only [hh]


end SPR.N9.FreePin.Layout
end
