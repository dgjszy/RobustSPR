import SPR.N9.BothValues.Upper

/-!
# Two joint inequalities without weak contact locations
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


theorem q_lt : Q C < P C := across C C.vy (yδ C)

theorem outer_bound :
    (unit C-loss C)*unit C ^ 2*span C ^ 2 <
      (P C+B C)*(P C-right C.O C.v)*(D C+B C)*(D C-P C)*(D C-Q C) := by
  have hu := unit_pos C
  have ha := residual C
  have ht := add_pos (Dpos C) (core_pos C)
  have hq := sub_pos.mpr ((q_lt C).trans (pk C))
  have hm : P C < right C.γ C.v := across C C.vγ (C.γn.trans C.ny)
  have hp := add_pos (Dpos C) (left_pos (ρv C))
  have hs := mul_pos (mul_pos ht (sub_pos.mpr (pk C))) hq
  have h : (unit C-loss C)*unit C ^ 3*(1-fraction C) <
      (D C+left C.ρ C.v)*(D C+B C)*(D C-P C)*(D C-Q C) := by
    have hh := upper_k C
    unfold priceK at hh
    linarith only [hh,mul_lt_mul_of_pos_left hm (mul_pos (mul_pos hp ht) hq)]
  apply lt_of_mul_lt_mul_left _ (mul_pos hu ha).le
  linarith only [mul_lt_mul_of_pos_right h (pow_pos (span_pos C) 2),
    mul_lt_mul_of_pos_right (slope_first C) hs]

theorem lower_debit :
    rise C C.π * P C * drop C C.δ < debitF C * D C * drop C C.O := by
  have hm : P C < right C.γ C.v := across C C.vγ (C.γn.trans C.ny)
  have h := debit C
  have hp : 0 < debitF C := mul_pos (fraction_pos C) (Spos C)
  have ht : right C.Y C.v < D C := across C (vk C) C.kY
  unfold debitF S at *
  linarith only [h,mul_lt_mul_of_pos_right hm
    (mul_pos (rise_pos C (πpos C) (πv C)) (drop_pos C (vδ C))),
    mul_lt_mul_of_pos_right ht (mul_pos hp (drop_pos C (vO C)))]

theorem first_cut :
    rise C C.π * P C * drop C C.δ < right C.O C.v * D C * drop C C.O := by
  have h : debitF C < right C.O C.v := sub_pos.mp (residual_pos C)
  exact (lower_debit C).trans (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right h (Dpos C)) (drop_pos C (vO C)))

theorem small_debit :
    rise C C.π * drop C C.δ * span C < drop C C.O * unit C * drop C C.O := by
  have hu : D C < unit C := lt_add_of_pos_right _ (Zpos C)
  have he : right C.O C.v * span C < P C * drop C C.O := by
    change right C.O C.v * (P C+Z C) < P C * (right C.O C.v + Z C)
    linarith only [mul_lt_mul_of_pos_right (o_lt C) (Zpos C)]
  apply lt_of_mul_lt_mul_left _ (Ppos C).le
  linarith only [mul_lt_mul_of_pos_left (first_cut C) (span_pos C),
    mul_lt_mul_of_pos_right he (mul_pos (Dpos C) (drop_pos C (vO C))),
    mul_lt_mul_of_pos_left hu (mul_pos (Ppos C)
      (mul_pos (drop_pos C (vO C)) (drop_pos C (vO C))))]

end
end SPR.N9.BothValues
