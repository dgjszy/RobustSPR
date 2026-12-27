import SPR.N9.FreeTail.Bound

/-!
# Two positive terms of the same partial fraction evaluated at the first mark
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def headLowShare := (C.r - C.z) * (C.s - C.z) * (C.π - C.z)/
  ((C.c - C.z) * (C.a - C.z) * (C.b - C.z))
def headHighShare := (C.c - C.r) * (C.s - C.c) * (C.π - C.c)/
  ((C.c - C.z) * (C.c - C.a) * (C.c - C.b))

theorem pole_cap : C.headLowShare + C.headHighShare < 1 := by
  obtain ⟨T,ht⟩ := C.obtain_tail
  obtain ⟨L,hv,_⟩ := ht.compare
  have h := hv.polar_cap (sub_nonneg.mpr C.ωz.le) (sub_lt_sub_right C.zr C.ω)
  simp only [Twelve.Frame.zeroShare,Twelve.Frame.poleShare,moved,sub_sub_sub_cancel_right] at h
  simpa only [headLowShare,headHighShare,r,s,π,z,a,b,c,sub_sub_sub_cancel_right] using h

theorem zb : C.z < C.b := C.zη.trans C.ηb
theorem zc : C.z < C.c := C.zb.trans C.bc
theorem ac : C.a < C.c := C.aη.trans (C.ηb.trans C.bc)

theorem low_paid :
    C.earlyMass * ((C.π - C.z) / (C.b - C.z)) < C.headLowShare := by
  have hp := mul_pos C.earlyMass_pos
    (div_pos (sub_pos.mpr (C.zc.trans C.cπ)) (sub_pos.mpr C.zb))
  have hm := lt_mul_of_one_lt_left hp
    ((one_lt_div (sub_pos.mpr C.za)).mpr (sub_lt_sub_right C.aη C.z))
  refine hm.trans_eq ?_
  have hη := sub_pos.mpr C.zη
  unfold earlyMass headLowShare
  field_simp

theorem high_paid :
    (C.s - C.c) / (C.c - C.z) * ((C.π - C.c) / (C.c - C.b)) < C.headHighShare := by
  have hp := mul_pos (div_pos (sub_pos.mpr C.cs) (sub_pos.mpr C.zc))
    (div_pos (sub_pos.mpr C.cπ) (sub_pos.mpr C.bc))
  have hm := lt_mul_of_one_lt_left hp
    ((one_lt_div (sub_pos.mpr C.ac)).mpr (sub_lt_sub_left C.ra C.c))
  refine hm.trans_eq ?_
  unfold headHighShare
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

theorem mass_half : 2 * C.earlyMass * (C.c - C.z) < C.s - C.z := by
  have hc := sub_pos.mpr C.zc
  have he := sub_pos.mpr C.zη
  have hs := sub_pos.mpr (C.zc.trans C.cs)
  have hh : 2 * (C.r - C.z) < C.η - C.z := by linarith only [C.front.half,C.aη]
  unfold earlyMass
  field_simp
  linarith only [hh]


end SPR.N9.FreePin.Layout
end
