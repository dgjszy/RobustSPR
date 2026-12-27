import SPR.N9.FreeSeventh.Compare

/-!
# The seventh mark lies strictly beyond the third root on both axes
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem ky : C.k < C.y := C.kn.trans C.ny
theorem hy : C.h < C.y := C.hn.trans C.ny
theorem γy : C.γ < C.y := C.γn.trans C.ny
theorem yδ : C.y < C.δ := C.yp.trans (C.pN.trans C.Nδ)

def ySpan := C.normPt C.y - 1
def yCost := C.relRate C.y * C.fifthScale
def yLate := (C.N - C.n) / ((1 - C.chord.S) * (1 - C.chord.T))

theorem ySpan_pos : 0 < C.ySpan :=
  sub_pos.mpr (C.normPt_n.symm.trans_lt (C.normPt_mono C.ny))

theorem yCost_pos : 0 < C.yCost :=
  mul_pos (div_pos (C.φ_pos C.vy.le) (C.φ_pos C.vq.le)) C.fifthScale_pos

theorem yLate_pos : 0 < C.yLate :=
  div_pos (sub_pos.mpr C.nN)
    (mul_pos (sub_pos.mpr C.chord.so) (sub_pos.mpr C.chord.to_one))

theorem y_s : 0 < 1 - C.chord.S * C.normPt C.y := sub_pos.mpr (C.earlier_bound C.yp)
theorem y_t : 0 < 1 - C.chord.T * C.normPt C.y :=
  sub_pos.mpr (C.chord.before_T (C.normPt_pos C.vy) (C.earlier_bound C.yp))

theorem yNear :
    (C.N - C.n) * (1 - C.chord.S * C.normPt C.y) < (C.δ - C.y) * (1 - C.chord.S) := by
  have h := FreeSeventh.terminal_ratio C.ny C.yp C.pN C.Nδ
  have := C.lateUnit_pos
  have := sub_pos.mpr C.vp
  change (C.N - C.n) * (1 - C.backPt C.p * C.normPt C.y) < (C.δ - C.y) * (1 - C.backPt C.p)
  unfold backPt normPt
  field_simp
  unfold lateUnit
  linarith only [h]

theorem yLate_lt :
    C.yLate * ((1 - C.chord.S * C.normPt C.y) * (1 - C.chord.T * C.normPt C.y)) < C.δ - C.y := by
  have ht := mul_lt_mul_of_pos_left
    (C.normPt_n.symm.trans_lt (C.normPt_mono C.ny)) C.chord.tp
  have hh : 1 - C.chord.T * C.normPt C.y < 1 - C.chord.T := by linarith only [ht]
  have hc := mul_lt_mul C.yNear hh.le C.y_t
    (mul_pos (sub_pos.mpr C.yδ) (sub_pos.mpr C.chord.so)).le
  rw [yLate,div_mul_eq_mul_div,div_lt_iff₀
    (mul_pos (sub_pos.mpr C.chord.so) (sub_pos.mpr C.chord.to_one))]
  linarith only [hc]


end SPR.N9.FreePin.Layout
end
