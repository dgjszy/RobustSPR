import SPR.N9.SixthQuote.Bundle

/-!
# Retain both distances in the charge at x

The bound from the sixth contact alone also remembers the true pole d.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
variable (D : Frame)

def rawX := D.orderCost D.x * (D.x - D.i) * ((D.h - D.x) * D.bundle D.x)

def rateX := D.sideRatio * (D.x - D.i) * (D.h - D.x)

theorem x_debit : D.rateX * D.feeUnit < D.rawX := by
  have hh := sub_pos.mpr (D.xβ.trans D.βh)
  have ht := mul_lt_mul_of_pos_right D.side_paid (mul_pos (sub_pos.mpr
    (D.id'.trans D.dx)) hh)
  unfold rateX rawX
  convert ht using 1 <;> ring

def funds := D.mass * (D.i - D.τ) * (D.h - D.τ)

theorem Live.true_sixth {D : Frame} (h : D.Live) :
    D.rateX * (D.d - D.τ) < D.funds * (D.x - D.d) := by
  have ht : D.rawX = D.g * (D.x - D.d) := by
    rw [rawX,← D.unbundle,← h.x_eq]
  have hs : D.funds * D.feeUnit = D.g * (D.d - D.τ) := by
    rw [funds,← D.initial_unit,mul_assoc D.initial,← D.unbundle,← h.start_eq]
  apply lt_of_mul_lt_mul_right _ D.feeUnit_pos.le
  have hx := mul_lt_mul_of_pos_right D.x_debit (sub_pos.mpr D.τd)
  rw [ht] at hx
  rw [mul_right_comm D.rateX,mul_right_comm D.funds,hs]
  convert hx using 1
  ring

namespace Fifth
variable {D} (F : D.Fifth)

def rateV := F.headFloor * (D.i - D.τ) * (D.h - F.v)

theorem v_debit (b : F.Budget) :
    F.rateV * D.feeUnit < F.fifth := by
  have he := mul_lt_mul_of_pos_right (F.lower_head b) (sub_pos.mpr F.vh)
  have hu : F.fifthCost * (D.h - F.v) = F.plain := by
    unfold fifthCost plain
    ring
  rw [hu] at he
  refine lt_of_eq_of_lt ?_ ((mul_lt_mul_of_pos_right he D.bundle_pos).trans (F.plain_price b))
  unfold rateV feeUnit originUnit
  ring

/-- Only the original fifth pin and the real x are used in the two summands. -/
theorem joint_charge (b : F.Budget) (h : D.Live) :
    (D.x - F.v) * F.rateV + (F.v - D.τ) * D.rateX < (D.x - F.v) * D.funds := by
  have hp := (mul_lt_mul_of_pos_left (F.v_debit b) (sub_pos.mpr F.vx)).trans F.quote_first
  have hq := mul_lt_mul_of_pos_left D.x_debit (sub_pos.mpr F.tv)
  have he := add_lt_add hp hq
  unfold rawX at he
  rw [← F.interpolate h,D.initial_unit] at he
  apply lt_of_mul_lt_mul_right _ D.feeUnit_pos.le
  rw [add_mul,mul_assoc,mul_assoc (F.v - D.τ),mul_assoc (D.x - F.v) D.funds]
  exact he

end Fifth
end
end SPR.N9.Twelve.Frame
