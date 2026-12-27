import SPR.N9.FreeChord.Scale
import SPR.N9.FreeChord.Slope

/-!
# Joint strict upper bounds at the sixth and seventh physical marks
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

open FreeChord

theorem priceSlope_lt : C.chord.d * C.chord.S < 1 := by
  have he : C.backPt C.q < C.relRate C.p * C.backPt C.p := by
    have hp := sub_pos.mpr C.vp
    have hq := sub_pos.mpr C.vq
    have hf := C.φ_pos C.vq.le
    have hu := C.lateUnit_pos
    have hh := C.φ_step
    unfold backPt relRate
    field_simp at hh ⊢
    linarith only [hh]
  change C.priceSlope * C.backPt C.p < 1
  rw [priceSlope,div_mul_eq_mul_div,div_lt_one (sub_pos.mpr C.fee_span)]
  linarith only [he]

theorem earlier_bound {t : ℝ} (ht : t < C.p) : C.chord.S * C.normPt t < 1 :=
  (mul_lt_mul_of_pos_left (C.normPt_mono ht) C.chord.sp).trans_eq (C.backPt_inv C.vp)

def chordBill (t : ℝ) :=
  C.measureZ C.v + (-C.measureZ t) / ((1 - C.chord.S * C.normPt t) * (1 - C.chord.T * C.normPt t))

/-- The same inequality applies on the whole interval between v and p,
including both x and y. -/
theorem chord_cap {t : ℝ} (ht : C.v < t) (hp : t < C.p) :
    C.chordBill t < C.normPt t * C.chord.quote (C.normPt t) := by
  have hh := C.chord.budget (C.normPt_pos ht) (C.earlier_bound hp) C.eighth_rev C.ninth_rev
  unfold chordBill measureZ
  rwa [C.normPt_v]

theorem xp' : C.x < C.p := C.xk.trans (C.kn.trans C.np)

theorem sixth_cap :
    (1 - C.chord.T * C.normPt C.x) * C.chordBill C.x < C.normPt C.x * C.chord.pivot := by
  have hh := C.chord_cap C.vx C.xp'
  have hx := C.normPt_pos C.vx
  have hp := C.earlier_bound C.xp'
  have ht := sub_pos.mpr (C.chord.before_T hx hp)
  linarith only [mul_lt_mul_of_pos_left hh ht,
    mul_lt_mul_of_pos_left (C.chord.pivot_lt hx hp) hx]

theorem seventh_cap :
    C.chordBill C.y < C.chord.offset - C.chord.rebate+
      C.chord.d * C.chord.L * (C.normPt C.y - 1) := by
  have hy := C.normPt_n.symm.trans_lt (C.normPt_mono C.ny)
  exact (C.chord_cap C.vy C.yp).trans
    (C.chord.seventh_upper hy (C.earlier_bound C.yp) C.priceSlope_lt.le)


end SPR.N9.FreePin.Layout
end
