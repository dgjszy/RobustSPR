import SPR.N8.Reverse567.Even
import SPR.N8.Reverse567.Coefficients

/-!
# The even endpoint budget (227) in physical distances

R is multiplied by the positive leading scale f. The translated expression
Y−w+L is (i²+iY+Y²)/(w+i+Y).
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def firstLoss (B : Frame) := (B.ρ-B.α)*(B.π-B.α)
def debt (B : Frame) := B.gapE*(B.γ-B.i)-B.firstLoss
def excess (B : Frame) := B.γ-B.Y-B.gapE
def reserve (B : Frame) (w : ℝ) := B.O-w-B.f*(B.δ-w+B.excess)
def unitK (B : Frame) (w : ℝ) := w+B.i+B.Y
def adjustK (B : Frame) (w : ℝ) := B.α*B.unitK w+w*B.i+(B.i+w)*B.Y

theorem reserveEq (B : Frame) (w : ℝ) :
    B.reserve w = B.e3 + (B.i + B.Y + B.α + w) * (B.f - 1) := by
  unfold reserve excess gapE e3
  ring

set_option maxHeartbeats 600000 in
-- Collect the degree-five identity for the three ordinary width coefficients.
/-- An identity separating all three nonnegative ordinary coefficients. -/
theorem budgetEq (B : Frame) (w : ℝ) :
    B.unitK w * B.f * (B.excess * (B.δ - B.Y) - B.debt) -
      (B.i ^ 2 + B.i * B.Y + B.Y ^ 2) * B.reserve w =
      B.unitK w * B.e2 + B.adjustK w * B.e3 + B.α * B.adjustK w * (B.f - 1) := by
  unfold reserve excess debt gapE firstLoss adjustK unitK e2 e3
  ring

variable {w : ℝ} (P : B.Pivot w) (C : B.Coefficients)

theorem Pivot.Kpos (P : B.Pivot w) : 0 < B.unitK w := add_pos (add_pos P.pw B.ip) B.Yp

include C P

theorem Coefficients.reserveNN : 0 ≤ B.reserve w := by
  rw [reserveEq]
  exact add_nonneg C.even3 (mul_nonneg
    (add_pos (add_pos (add_pos B.ip B.Yp) B.αp) P.pw).le (sub_nonneg.mpr C.even4))

theorem Coefficients.upper :
    (B.i ^ 2 + B.i * B.Y + B.Y ^ 2) * B.reserve w ≤
      B.unitK w * B.f * (B.excess * (B.δ - B.Y) - B.debt) := by
  apply sub_nonneg.mp
  rw [budgetEq]
  have h : 0 < B.adjustK w := add_pos
    (add_pos (mul_pos B.αp P.Kpos) (mul_pos P.pw B.ip)) (mul_pos (add_pos B.ip P.pw) B.Yp)
  exact add_nonneg (add_nonneg (mul_nonneg P.Kpos.le C.even2) (mul_nonneg h.le C.even3))
    (mul_nonneg (mul_pos B.αp h).le (sub_nonneg.mpr C.even4))

omit C P

include H

theorem Data.debtCost : B.firstLoss * (B.γ - B.α) < B.debt * (B.δ - B.i) := by
  have he : B.E B.α < B.E B.i := by
    apply lt_of_mul_lt_mul_left _ B.αp.le
    linarith only [H.em B.αp B.αi,mul_pos (H.ep _ B.αp) (sub_pos.mpr B.αi)]
  simp only [E,Layout.lowE,Layout.highE,sub_self,zero_mul,mul_zero,sub_zero] at he
  apply lt_of_mul_lt_mul_left _ (mul_pos B.fp (sub_pos.mpr B.αi)).le
  unfold debt gapE firstLoss
  linarith only [he]

theorem Data.debtPos : 0 < B.debt := by
  have hp := mul_pos (sub_pos.mpr B.αρ) (sub_pos.mpr (B.αρ.trans B.ρπ))
  exact pos_of_mul_pos_left ((mul_pos hp (sub_pos.mpr (B.αi.trans B.iγ))).trans H.debtCost)
    (sub_pos.mpr B.iδ).le

theorem Data.debtBound : B.gapE * (B.γ - B.i) * (B.γ - B.α) <
    B.debt * (B.γ + B.δ - B.i - B.α) := by
  have he := H.debtCost
  unfold debt at he ⊢
  linarith only [he]

include C P

theorem Data.excessPos : 0 < B.excess := by
  have hnn := mul_nonneg (add_nonneg (add_nonneg (sq_nonneg B.i)
    (mul_pos B.ip B.Yp).le) (sq_nonneg B.Y)) (C.reserveNN P)
  have hh := nonneg_of_mul_nonneg_right (hnn.trans (C.upper P)) (mul_pos P.Kpos B.fp)
  exact pos_of_mul_pos_left (H.debtPos.trans_le (sub_nonneg.mp hh)) (sub_pos.mpr B.Yδ).le

end Frame

end
end SPR.N8.Reverse567
