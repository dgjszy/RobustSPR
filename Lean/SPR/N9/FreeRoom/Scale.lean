import SPR.N9.FreeFloor.Joint

/-!
# Three simultaneous lower bounds for the physical late scale
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def roomShare := C.oddRoom / C.lateUnit
def threeEarly := C.v - C.z + (C.K - C.z) + (C.ξ - C.z)

theorem roomShare_pos : 0 < C.roomShare := div_pos C.room_pos C.lateUnit_pos
theorem threeEarly_pos : 0 < C.threeEarly :=
  add_pos (add_pos (sub_pos.mpr C.zv) (sub_pos.mpr C.zK)) (sub_pos.mpr C.zξ)

theorem lateScale_unit : C.lateScale * C.lateUnit = C.fifthScale * (C.N - C.v) := by
  rw [lateScale,normPt,mul_assoc,div_mul_cancel₀ _ C.lateUnit_pos.ne']

theorem roomShare_unit : C.roomShare * C.lateUnit = C.oddRoom :=
  div_mul_cancel₀ _ C.lateUnit_pos.ne'

theorem lateScale_drop :
    (1 + C.roomShare) * C.lateUnit + C.threeEarly * (1 - C.fifthScale) ≤ C.lateScale * C.lateUnit := by
  rw [add_mul,one_mul,C.roomShare_unit,C.lateScale_unit]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
    (sub_nonneg.mpr C.scale_ceiling))) (C.odd_late C.v)
  unfold threeEarly
  linarith only [C.zpos]

theorem lateScale_room : 1 + C.roomShare ≤ C.lateScale := by
  apply le_of_mul_le_mul_right _ C.lateUnit_pos
  exact (le_add_of_nonneg_right (mul_nonneg C.threeEarly_pos.le
    (sub_nonneg.mpr C.scale_ceiling))).trans C.lateScale_drop

theorem sN : 1 < C.chord.S * C.normPt C.N := by
  have hh : C.chord.S * C.normPt C.p = 1 := C.backPt_inv C.vp
  exact hh.symm.trans_lt (mul_lt_mul_of_pos_left (C.normPt_mono C.pN) C.chord.sp)

theorem lateScale_s : C.fifthScale < C.chord.S * C.lateScale := by
  rw [lateScale,mul_left_comm]
  exact lt_mul_of_one_lt_right C.fifthScale_pos C.sN

theorem lateScale_mix :
    C.threeEarly + C.lateUnit * (1 + C.roomShare) <
      (C.chord.S * C.threeEarly + C.lateUnit) * C.lateScale := by
  linarith only [C.lateScale_drop,mul_lt_mul_of_pos_left C.lateScale_s C.threeEarly_pos]

theorem lateScale_t : C.chord.T * C.lateScale < 1 := by
  have h : C.chord.T * C.normPt C.q = 1 := C.backPt_inv C.vq
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left ?_ C.chord.tp) h
  exact (mul_le_of_le_one_left (C.normPt_pos (C.vn.trans C.nN)).le C.scale_ceiling).trans_lt
    (C.normPt_mono (C.Nδ.trans C.δq))

theorem roomShare_t : C.chord.T * (1 + C.roomShare) < 1 :=
  (mul_le_mul_of_nonneg_left C.lateScale_room C.chord.tp.le).trans_lt C.lateScale_t


end SPR.N9.FreePin.Layout
end
