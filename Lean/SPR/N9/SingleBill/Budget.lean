import SPR.N9.SingleBill.Strike
import SPR.N9.SingleBill.Combine
import SPR.N9.SingleScale.Last

/-!
# The scalar budget at the physical point
-/

noncomputable section
namespace SPR.N9.SingleBill
open Dyadic SingleCalc SingleScale WindowProof

/-- Two exact expenditures drawn from the same interval. -/
structure Budget (t : Layout) : Prop where
  late : t.paid * t.Z < t.μ * (t.D - t.X)
  joint : t.fifthPrice * line t.roomRate t.Y + t.xFee * t.Z < t.μ

theorem budget (C : Pole44.Chart) (hs : C.row = 6) : Budget (readout C) :=
  ⟨early_late C hs,joint C hs⟩

namespace Budget
variable {t : Layout} (u : Budget t)
include u

theorem late_only : t.xFee * t.Z < t.μ :=
  lt_of_le_of_lt (le_add_of_nonneg_left (mul_nonneg t.fifth_pos.le
    (line_nonneg t.room_le t.Y_pos.le t.Y_lt.le))) u.joint

theorem reserve (ho : t.Outer) : (1 - 6 * t.Z) * t.baseFee < 5 * t.μ := by
  have he : t.Y * (1 - t.Z) < 5 * t.Z := (lt_div_iff₀ (sub_pos.mpr t.Z1)).mp ho.relative
  have hs : (1 - 6 * t.Z) * t.Y < 5 * t.Z * (1 - t.Y) := by linarith only [he]
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr t.Y_lt)).mp
  rw [mul_assoc,t.balance]
  linarith only [mul_lt_mul_of_pos_right hs t.xFee_pos,
    mul_lt_mul_of_pos_right u.late_only (sub_pos.mpr t.Y_lt)]

theorem strike (q : Quote)
    (ha : val q.a ≤ t.xFee) (hb : val q.b ≤ t.baseFee) (hr : val q.room ≤ 1)
    (hl : t.roomRate ≤ val q.room) (hz : val q.z ≤ t.Z)
    (hA : val q.first ≤ t.fifthPrice) (hB : val q.second * (1 - t.Z) ≤ t.fifthPrice) :
    val (SingleCalc.strike q) < t.μ := by
  have hy := (mul_le_mul_of_nonneg_right hb (sub_pos.mpr t.Y_lt).le).trans_eq t.balance
  have hc := strike_le q t.Y_pos.le t.Y_lt.le t.Z1.le ha hy hr hz hA hB
  refine lt_of_le_of_lt (hc.trans ?_) u.joint
  exact add_le_add (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hl (sub_pos.mpr t.Y_lt).le) _)
    t.fifth_pos.le) le_rfl

end Budget

end SPR.N9.SingleBill
end
