import SPR.N9.OddTransfer.Fourth

/-!
# Eliminating u jointly from the fourth and fifth readings

Compare the lower expenditure at w with the affine balance at v.
The residual has positive coefficient because the original budget
was strict. No extremal shape of the odd width is assumed.
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section
variable {D : Frame} (F : D.Fifth)

def rentV := (D.x - F.v) * (D.h - F.v) * F.directHead * (F.v - D.i)
def remainingX := (D.x - F.v) * D.funds - (F.v - D.τ) * D.rateX

theorem rent_pos : 0 < F.rentV :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr F.vx) (sub_pos.mpr F.vh)) F.direct_pos)
    (sub_pos.mpr (F.iu.trans F.uv))

theorem Linked.affine {F : D.Fifth} (h : F.Linked) :
    F.rentV * F.oddDistance < F.remainingX * (F.v - F.u) := by
  have he := lt_sub_iff_add_lt.mpr h.price
  have hr := mul_lt_mul_of_pos_right he (sub_pos.mpr F.uv)
  apply lt_of_eq_of_lt _ hr
  have hs := sub_pos.mpr F.uv
  unfold rentV oddScale
  field_simp

theorem Linked.balance {F : D.Fifth} (h : F.Linked) (b : F.Budget) :
    0 < F.remainingX :=
  pos_of_mul_pos_left ((mul_pos F.rent_pos (F.distance_pos b)).trans h.affine)
    (sub_pos.mpr F.uv).le

theorem Linked.eliminate {F : D.Fifth} (h : F.Linked) (b : F.Budget)
    {w A B : ℝ} (hb : 0 < B) (hw : A < B * (F.u - w)) :
    A * (F.rentV + F.remainingX) <
      B * (F.remainingX * (F.v - w) - F.rentV * (w - D.τ + F.lost)) := by
  have hu := mul_lt_mul_of_pos_right hw (add_pos F.rent_pos (h.balance b))
  have hv := mul_lt_mul_of_pos_left h.affine hb
  unfold oddDistance at hv
  linarith only [hu,hv]

end
end SPR.N9.Twelve.Frame.Fifth

namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8
variable (C : Chart)

/-- The strict joint price has no explicit third odd root or odd gain. -/
theorem fourth_fifth (hs : C.row = 6) {L : Twin.Pair} (h : (C.capture hs L).Live) :
    let F := C.realFifth hs L
    let D := C.capture hs L
    C.purchase * (F.rentV + F.remainingX) <
      D.entry * (C.δ - C.w) * (F.remainingX * (C.v - C.w) -
        F.rentV * (C.w - C.τ + C.oddGap)) := by
  have he := h.actual_prices.1
  have hw := C.wν.trans (C.νN.trans C.Nδ)
  exact (C.odd_link hs h).eliminate (Room115.odd_single C hs L).first_budget
    (mul_pos he (sub_pos.mpr hw)) (C.fourth_floor hs h)

end
end SPR.N9.Pole44.Chart
