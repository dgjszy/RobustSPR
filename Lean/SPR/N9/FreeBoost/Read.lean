import SPR.N9.FreeBoost.Lift

/-!
# Lifted secant and interior contributions using only the original contacts
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

open FreeChord

theorem eighth_extra :
    C.endBase C.p * C.lastRatio C.p < C.endZ C.p := by
  have hp : (C.sheet false true).eval C.p = 0 := by
    rw [sheet,taylor_eval,p,sub_add_cancel]
    exact C.seven.zero _ _ (by decide) (by decide)
  have h := C.endZ_eq C.vp.le hp
  have he := mul_lt_mul_of_pos_left (sub_lt_sub_right C.Nδ C.p)
    (mul_pos (C.endBase_pos le_rfl) (sub_pos.mpr (C.pq.trans C.ql)))
  have := sub_pos.mpr C.ql
  have := sub_pos.mpr C.pN
  unfold lastRatio
  field_simp
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr C.pN).le
  linarith only [h,he]

theorem lifted_rev :
    C.lifted.weight C.lifted.S * (1 - C.lifted.d * (C.lifted.S - C.lifted.T)) <
      rev C.chordGain (C.normPt C.d) (C.normPt C.j) C.lifted.S := by
  change C.chord.weight (C.backPt C.p) * (1 - (C.chord.d - C.liftSlope) * (C.chord.S - C.chord.T)) <
    rev _ _ _ (C.backPt C.p)
  rw [C.lifted_eq,← mul_assoc,← C.rev_base C.vp,C.rev_read C.vp]
  rw [mul_assoc,mul_assoc]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left C.eighth_extra C.scaleZ_pos)
    (sq_pos_of_pos (C.backPt_pos C.vp))

theorem lifted_cap {t : ℝ} (ht : C.v < t) (hp : t < C.p) :
    C.chordBill t < C.normPt t * C.lifted.quote (C.normPt t) := by
  have hh := C.lifted.budget (C.normPt_pos ht) (C.earlier_bound hp) C.lifted_rev C.ninth_rev
  unfold chordBill measureZ
  rw [C.normPt_v]
  exact hh

theorem lifted_six :
    (1 - C.chord.T * C.normPt C.x) * C.chordBill C.x < C.normPt C.x * C.lifted.pivot := by
  have hh := C.lifted_cap C.vx C.xp'
  have hx := C.normPt_pos C.vx
  have hp := C.earlier_bound C.xp'
  have ht := sub_pos.mpr (C.chord.before_T hx hp)
  have he : (1 - C.chord.T * C.normPt C.x) * C.lifted.quote (C.normPt C.x) < C.lifted.pivot :=
    C.lifted.pivot_lt hx hp
  linarith only [mul_lt_mul_of_pos_left hh ht,mul_lt_mul_of_pos_left he hx]

theorem lifted_seven :
    C.chordBill C.y < C.lifted.offset - C.lifted.rebate+
      C.lifted.d * C.lifted.L * C.ySpan := by
  have hy := C.normPt_n.symm.trans_lt (C.normPt_mono C.ny)
  exact (C.lifted_cap C.vy C.yp).trans
    (C.lifted.seventh_upper hy (C.earlier_bound C.yp) C.lifted_lt.le)


end SPR.N9.FreePin.Layout
end
