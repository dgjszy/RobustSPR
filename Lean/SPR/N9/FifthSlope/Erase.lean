import SPR.N9.FifthSlope.Both
import SPR.N9.OddTransfer.Combine

/-!
# A quadratic obstruction in the remaining sixth-row balance

The two terms depend only on early roots, the fifth and sixth marks
and the third weak even root. In particular neither d nor k is required.
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section
variable {D : Frame} (F : D.Fifth)

def shortRate :=
  1 / (F.v - D.r) + 1 / (F.v - D.s) - 1 / (F.v - D.c) - 1 / (F.v - D.η) -
  1 / (D.h - F.v)

def crossTerm :=
  F.directHead * (D.h - F.v) * (F.v - D.τ) * (F.v - D.i) * (D.x - D.τ) * D.rateX

def baseBill := (D.x - F.v) * (F.costAt F.shortRate * (D.h - F.v))

theorem rateX_pos : 0 < D.rateX :=
  mul_pos (mul_pos D.side_pos (sub_pos.mpr (D.id'.trans D.dx))) (sub_pos.mpr (D.xβ.trans D.βh))

theorem rem_pos (h : D.Live) : 0 < F.remainingX := by
  have hu : 0 < D.funds := mul_pos (mul_pos D.mass_pos (sub_pos.mpr D.τi)) (sub_pos.mpr D.τh)
  have hv := mul_pos (sub_pos.mpr F.vd) (add_pos hu (rateX_pos (D := D)))
  unfold remainingX
  linarith only [h.true_sixth,hv]

theorem ratio_gap (h : D.Live) :
    (D.x - D.τ) * D.rateX / ((D.x - F.v) * F.remainingX) <
      1 / (D.d - F.v) - 1 / (D.x - F.v) := by
  have hv := sub_pos.mpr F.vx
  have hd := sub_pos.mpr F.vd
  have hr := F.rem_pos h
  field_simp
  unfold remainingX
  linarith only [mul_lt_mul_of_pos_left h.true_sixth hv]

theorem erase (h : D.Live) (a : F.Tests) :
    0 < F.remainingX ∧
      (D.x - F.v) * (F.costAt 0 * (D.h - F.v)) < F.remainingX ∧
      F.crossTerm < F.remainingX * (F.remainingX - F.baseBill) := by
  have hr := F.rem_pos h
  refine ⟨hr, lt_sub_iff_add_lt.mpr (a.price 0 (le_max_left _ _)),?_⟩
  let z := F.shortRate + (D.x - D.τ) * D.rateX / ((D.x - F.v) * F.remainingX)
  have hz : z ≤ max 0 (F.debit + F.rateExtra) := by
    apply le_trans _ (le_max_right _ _)
    have hw := one_div_lt_one_div_of_lt (sub_pos.mpr F.vx)
      (sub_lt_sub_right (D.xβ.trans D.βk) F.v)
    unfold z shortRate debit
    linarith only [F.ratio_gap h,hw,F.rateExtra_pos]
  have hu : (D.x - F.v) * (F.costAt z * (D.h - F.v)) < F.remainingX :=
    lt_sub_iff_add_lt.mpr (a.price z hz)
  rw [mul_sub,lt_sub_iff_add_lt]
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hu hr)
  have hv := sub_pos.mpr F.vx
  unfold crossTerm baseBill costAt z
  field_simp
  ring

end
end SPR.N9.Twelve.Frame.Fifth
