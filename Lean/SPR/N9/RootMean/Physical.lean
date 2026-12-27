import SPR.N9.RootMean.Costs

/-!
# A joint bound for the four late roots on both single charts
-/
namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8 Real
variable (C : Chart)

/-- The inequality allows stronger estimates at both weak roots. -/
theorem compare4 (hs : C.row = 6) (L : Twin.Pair) {u v : ℝ}
    (hp : 0 ≤ u) (hu : u < (C.capture hs L).cash C.r)
    (hv : (C.capture hs L).cash C.s ≤ v) :
    C.price4 C.r u (C.mean4 C.r) <
      C.price4 C.s v (C.mean4 C.r - (C.s - C.r)) + (C.s - C.r) := by
  have hd := C.weak_order.trans C.sd
  refine lt_of_lt_of_le ?_ ((C.fee_gap hs L).trans (add_le_add_left ?_ _))
  · exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (sqrt_lt_sqrt (mul_nonneg hp C.first_weight.le)
        (mul_lt_mul_of_pos_right hu C.first_weight)) (pow_pos (C.mean_pos hd) 2))
      (C.span_pos hd)
  · exact div_le_div_of_nonneg_right (mul_le_mul
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_right hv C.next_weight.le))
      (pow_le_pow_left₀ (C.mean_pos C.sd).le (le_sub_iff_add_le.mpr C.mean_shift) 2)
      (sq_nonneg _) (sqrt_nonneg _)) (C.span_pos C.sd).le

/-- Only the early prices and one geometric mean are left in the comparison. -/
theorem four_cost (hs : C.row = 6) {L : Twin.Pair} (h : (C.capture hs L).Live) :
    let D := C.capture hs L
    C.price4 C.r D.entryA (C.mean4 C.r) <
      C.price4 C.s D.entry (C.mean4 C.r - (C.s - C.r)) + (C.s - C.r) := by
  let D := C.capture hs L
  have ha : D.a < D.d := D.ab'.trans D.bd'
  apply C.compare4 hs L
  · rw [← h.pay_a]
    exact (D.cash_pos ha).le
  · rw [← h.pay_a]
    exact D.strict_cash D.ra D.ab' D.bd'
  · rw [Twelve.Frame.entry,← h.pay_b]
    exact D.cash_falls (D.bc.trans D.cs) D.sd

end
end SPR.N9.Pole44.Chart
