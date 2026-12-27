import SPR.N9.FreeMass.Gain
import SPR.N9.Ratio115.Physical
import SPR.N9.Initial115.Real

/-!
# Positive prices measured from the actual first contact
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def earlyMass := (C.r - C.z) * (C.s - C.z) / ((C.c - C.z) * (C.η - C.z))
def windowFee := (C.η - C.z) / (C.a - C.z) * ((C.π - C.z) / (C.b - C.z))
def secondFee := (C.ρ - C.z) / (C.a - C.z) * ((C.c - C.z) / (C.b - C.z))
def rawShape := (C.v - C.r) * (C.v - C.s) / ((C.v - C.c) * (C.v - C.ξ))
def fifthShape := C.rawShape * ((C.v - C.i) / (C.v - C.K))
def fifthHeight := (C.h - C.v) / (C.h - C.z)
def lateRisk := (C.v - C.z) / (C.i - C.z) * ((C.k - C.i) / (C.k - C.v)) * ((C.q - C.k) / (C.q - C.z))

theorem sv : C.s < C.v := C.su.trans (C.ui.trans (C.iK.trans C.Kv))

theorem rawShape_gt : 1 < C.rawShape := by
  have hh := C.upper_fourth.trans (C.rising (C.ui.trans (C.iK.trans C.Kv)))
  rw [rawShape,one_lt_div (mul_pos (sub_pos.mpr (C.cs.trans C.sv))
    (sub_pos.mpr (C.ξs.trans C.sv)))]
  exact sub_pos.mp hh

theorem fifthShape_gt : 1 < C.fifthShape :=
  one_lt_mul_of_lt_of_le C.rawShape_gt ((one_le_div (sub_pos.mpr C.Kv)).mpr
    (sub_le_sub_left C.iK.le _))

theorem windowFee_gt : 1 < C.windowFee := by
  have h₁ := (one_lt_div (sub_pos.mpr C.za)).mpr (sub_lt_sub_right C.aη C.z)
  have h₂ := (one_lt_div (sub_pos.mpr (C.zη.trans C.ηb))).mpr
    (sub_lt_sub_right (C.bc.trans C.cπ) C.z)
  exact one_lt_mul_of_lt_of_le h₁ h₂.le

theorem secondFee_gt : 1 < C.secondFee := by
  have h₁ := (one_lt_div (sub_pos.mpr C.za)).mpr (sub_lt_sub_right C.aρ C.z)
  have h₂ := (one_lt_div (sub_pos.mpr (C.zη.trans C.ηb))).mpr (sub_lt_sub_right C.bc C.z)
  exact one_lt_mul_of_lt_of_le h₁ h₂.le


end SPR.N9.FreePin.Layout
end
