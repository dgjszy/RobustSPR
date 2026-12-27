import SPR.N9.FreeBoost.Pair

/-!
# The end-distance parameter at the fifth and sixth marks also prices the head
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def endFraction := (C.q - C.v) / (C.l - C.v)
def jFraction := (C.q - C.v) / (C.j - C.v)
def headTerm := C.latePremium C.l * C.coreGain * C.fifthHeight

theorem vl : C.v < C.l := C.vq.trans C.ql
theorem endFraction_pos : 0 < C.endFraction := div_pos (sub_pos.mpr C.vq) (sub_pos.mpr C.vl)
theorem endFraction_lt : C.endFraction < 1 :=
  (div_lt_one (sub_pos.mpr C.vl)).mpr (sub_lt_sub_right C.ql C.v)
theorem jFraction_gt : 1 < C.jFraction :=
  (one_lt_div (sub_pos.mpr C.vj)).mpr (sub_lt_sub_right C.jq C.v)

theorem weight_fraction :
    (1 - C.endFraction) * C.chordLengthRatio = C.endFraction := by
  have := sub_pos.mpr C.ql
  have := sub_pos.mpr C.vl
  unfold endFraction chordLengthRatio
  field_simp
  ring

theorem jFraction_p : C.chord.S < C.chord.T * C.jFraction := by
  have := sub_pos.mpr C.vq
  have := sub_pos.mpr C.vp
  have := sub_pos.mpr C.vj
  have := C.lateUnit_pos
  change C.backPt C.p < C.backPt C.q*_
  unfold backPt jFraction
  field_simp
  linarith only [C.jp]

theorem jFraction_reflect : 11 < (5 + 6 * C.chord.T) * C.jFraction := by
  have := sub_pos.mpr C.vq
  have := sub_pos.mpr C.vj
  change 11 < (5 + 6 * C.backPt C.q)*_
  unfold backPt jFraction lateUnit
  field_simp
  linarith only [C.reflected_gap,C.hn]

theorem fraction_premium :
    C.latePremium C.l * (C.q - C.v + (C.v - C.z) * C.endFraction) =
      C.q - C.v + (C.v - C.z) * C.jFraction := by
  have := sub_pos.mpr C.vj
  have := sub_pos.mpr C.vl
  have := sub_pos.mpr (C.zv.trans C.vl)
  unfold latePremium endFraction jFraction
  field_simp
  ring

theorem tilt_height :
    C.fifthHeight * (C.lateUnit + C.chord.L * (C.v - C.z)) = C.lateUnit := by
  have := sub_pos.mpr C.vh
  have := sub_pos.mpr (C.zv.trans C.vh)
  change C.fifthHeight * (C.lateUnit + C.backPt C.h * (C.v - C.z)) = _
  unfold fifthHeight backPt
  field_simp
  ring

theorem headTerm_pos : 0 < C.headTerm :=
  mul_pos (mul_pos (one_pos.trans (C.premium_gt C.jl)) C.coreGain_pos) C.fifthHeight_pos

theorem head_price :
    C.headTerm / C.earlyMass + C.pFee * C.lateRisk < 1 - C.shiftLoss := by
  have h₁ := mul_lt_mul_of_pos_right
    (lt_mul_of_one_lt_right C.coreGain_pos C.fifthShape_gt) C.fifthHeight_pos
  have h₂ := lt_mul_of_one_lt_left C.lateRisk_pos
    (one_lt_mul_of_lt_of_le C.windowFee_gt C.secondFee_gt.le)
  have h₃ := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h₁ C.earlyMass_pos)
    (one_pos.trans (C.premium_gt C.jl))
  have h₄ := mul_lt_mul C.fee_p h₂.le C.lateRisk_pos (one_pos.trans (C.premium_gt C.jp)).le
  unfold headTerm
  rw [mul_assoc, mul_div_assoc]
  exact (add_lt_add h₃ h₄).trans C.marked_margin


end SPR.N9.FreePin.Layout
end
