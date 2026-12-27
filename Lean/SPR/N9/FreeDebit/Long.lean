import SPR.N9.FreeDebit.Cut

/-!
# The last positive contact is always less than 17/2 units past the first one

Here one unit is the distance from the first to the fifth positive contact.
The strict bound is for q itself, so also for every earlier contact.
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem height_bill :
    866 * (C.q - C.z) * (C.h - C.v) < 1000 * (C.k - C.z) * (C.h - C.z) := by
  have h := (mul_lt_mul_of_pos_right C.core_constant C.fifthHeight_pos).trans C.first_paid
  have ht := h.trans (mul_lt_of_lt_one_right C.shortRatio_pos (sub_lt_self _ C.earlyLoss_pos))
  have hh := sub_pos.mpr (C.zk.trans C.kh)
  have hq := sub_pos.mpr C.zq
  rw [fifthHeight,shortRatio,← mul_div_assoc,div_lt_div_iff₀ hh hq] at ht
  linarith only [ht]

/-- The only terminal input to the long - tail argument consists of two
inequalities in j. The first uses the residual, the second the true K corner. -/
theorem bounded_tail : 2 * (C.q - C.z) < 17 * (C.v - C.z) := by
  have hn : (C.q - C.z - (C.j - C.z)) ^ 2 < (C.j - C.z) * (C.j - C.z - (C.x - C.z)) := by
    simpa only [sub_sub_sub_cancel_right] using C.narrow_tail
  have hr : 6 * (C.j - C.z - (C.h - C.z)) < 5 * (C.q - C.z - (C.j - C.z)) := by
    simpa only [sub_sub_sub_cancel_right] using C.reflected_gap
  apply FreeDebit.paid_cut (sub_pos.mpr C.zv) (sub_lt_sub_right (C.vd.trans C.dx) C.z)
    (sub_lt_sub_right C.xj C.z) (sub_lt_sub_right C.kh C.z) _ hn hr
  · simpa only [sub_sub_sub_cancel_right] using C.height_bill
  · linarith only [C.height_limit,C.iv]

theorem tail_length : 2 * (C.q - C.v) < 15 * (C.v - C.z) := by
  linarith only [C.bounded_tail]


end SPR.N9.FreePin.Layout
end
