import SPR.N9.FifthSlope.Price
import SPR.N9.FifthSlope.Minimum

/-!
# Keeping the fifth derivative and the sixth reading simultaneously
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section
variable {D : Frame} (F : D.Fifth)

theorem slope_paid (b : F.Budget) (m : F.Minimum)
    {z : ℝ} (hz : z ≤ max 0 (F.debit + F.rateExtra)) :
    F.costAt z * (D.h - F.v) * D.feeUnit < F.fifth := by
  have hp := mul_lt_mul_of_pos_right (F.derivative_cost b m hz) (sub_pos.mpr F.vh)
  have he : F.fifthCost * (D.h - F.v) = F.plain := by unfold fifthCost plain; ring
  rw [he] at hp
  refine lt_of_eq_of_lt ?_ ((mul_lt_mul_of_pos_right hp D.bundle_pos).trans (F.plain_price b))
  unfold feeUnit
  ring

/-- Both bounds use the actual derivative, including when the corner has higher multiplicity. -/
structure Tests : Prop where
  pole : ∀ z ≤ max 0 (F.debit + F.rateExtra),
    F.costAt z * (D.h - F.v) * F.fraction D.k * (D.d - D.τ) < D.funds * (D.d - F.v)
  price : ∀ z ≤ max 0 (F.debit + F.rateExtra),
    (D.x - F.v) * (F.costAt z * (D.h - F.v)) + (F.v - D.τ) * D.rateX <
      (D.x - F.v) * D.funds

theorem tests (b : F.Budget) (m : F.Minimum) (h : D.Live) : F.Tests := by
  constructor
  · intro z hz
    have ht := mul_lt_mul_of_pos_right (F.slope_paid b m hz) (F.fraction_pos (F.vb.trans D.βk))
    rw [F.fifth_identity,← F.charge_eq] at ht
    have hs : D.funds * D.feeUnit = D.g * (D.d - D.τ) := by
      rw [funds,← D.initial_unit, mul_assoc D.initial,← D.unbundle,← h.start_eq]
    apply lt_of_mul_lt_mul_right _ D.feeUnit_pos.le
    rw [mul_right_comm D.funds, hs]
    convert mul_lt_mul_of_pos_right ht (sub_pos.mpr D.τd) using 1 <;> ring
  intro z hz
  have hp := mul_lt_mul_of_pos_left (F.slope_paid b m hz) (sub_pos.mpr F.vx)
  have hq := mul_lt_mul_of_pos_left D.x_debit (sub_pos.mpr F.tv)
  have he := add_lt_add (hp.trans F.quote_first) hq
  unfold rawX at he
  rw [← F.interpolate h, D.initial_unit] at he
  apply lt_of_mul_lt_mul_right _ D.feeUnit_pos.le
  rw [add_mul, mul_assoc, mul_assoc (F.v - D.τ), mul_assoc (D.x - F.v) D.funds]
  exact he

end
end SPR.N9.Twelve.Frame.Fifth

namespace SPR.N9
noncomputable section
open SPR.N8

theorem Pole44.Chart.slope_tests (C : Pole44.Chart) (hs : C.row = 6)
    {L : Twin.Pair} (h : (C.capture hs L).Live) : (C.realFifth hs L).Tests :=
  (C.realFifth hs L).tests (Room115.odd_single C hs L).first_budget (C.fifth_minimum hs L) h

theorem FreePin.Layout.slope_tests (M : FreePin.Layout)
    {L : Twin.Pair} (h : (M.moved L).Live) : (M.realFifth L).Tests :=
  (M.realFifth L).tests (Room115.odd_free M L).first_budget (M.fifth_minimum L) h

end
end SPR.N9
