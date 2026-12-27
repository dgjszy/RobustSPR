import SPR.N9.LastNorm.Convex

/-!
# A third payment at the last weak even root

The shift of the lower residual and the multiplier used at its two
early samples are the same as at its late sample. No normalization
relates the leading coefficients of two different endpoint polynomials.
-/
namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8 Real
variable (C : Chart)

def last4 := √(C.gain true * C.leadPrice C.l * C.headPrice C.l * C.post C.l * C.l ^ 2)

theorem paid_last (hs : C.row = 6) (L : Twin.Pair) {N : Twin.Pair} (hn : C.Fact N) :
    √((C.capture hs L).shiftedLead * N.val C.l) = C.last4 := by
  have he := C.at_weak hn C.hl.le (.inr rfl)
  rw [quote,div_eq_iff (pow_pos (C.ph.trans C.hl) 2).ne'] at he
  change √(C.gain true / C.gain false * N.val C.l) = _
  unfold last4
  rw [he]
  congr 1
  have hp := C.gp false
  field_simp

theorem norm_at_three (hs : C.row = 6) (L : Twin.Pair) :
    let D := C.capture hs L
    (C.l - C.s) * C.price4 C.r (D.cash C.r) (C.mean4 C.r) ≤
      (C.l - C.r) * C.price4 C.s (D.cash C.s) (C.mean4 C.s) + (C.s - C.r) * C.last4 := by
  obtain ⟨N,hn⟩ := C.lowerFactor
  have hr : C.fiveLayout.X C.r = 0 := by
    change (C.r-C.r)*(C.s-C.r)*(C.h-C.r)*(C.l-C.r) = 0
    simp
  have ht : C.fiveLayout.X C.s = 0 := by
    change (C.r-C.s)*(C.s-C.s)*(C.h-C.s)*(C.l-C.s) = 0
    simp
  have hp : 0 < (C.capture hs L).shiftedLead := div_pos (C.gp true) (C.gp false)
  have hl := C.sj.trans C.jl
  have hu := LastNorm.outer (N := N) (Single.contact C hn).mean_pos.le C.rs hl
  dsimp only
  rw [← C.paid4 hs L hn C.τr (C.rs.trans C.sd) hr C.first_weight (C.initial_pos hn),
    ← C.paid4 hs L hn (C.τr.trans C.rs) C.sd ht C.next_weight (C.Lpos hn),
    ← C.paid_last hs L hn,sqrt_mul hp.le,sqrt_mul hp.le,sqrt_mul hp.le]
  convert mul_le_mul_of_nonneg_left hu (sqrt_nonneg (C.capture hs L).shiftedLead) using 1 <;> ring

/-- Eliminate the cash at r and s before comparing with the observed fourth reading. -/
theorem norm_limit (hs : C.row = 6) {L : Twin.Pair} (h : (C.capture hs L).Live) :
    let D := C.capture hs L
    (C.l - C.s) * C.price4 C.r D.entryA (C.mean4 C.r) <
      (C.l - C.r) * C.price4 C.s D.entry (C.mean4 C.s) + (C.s - C.r) * C.last4 := by
  let D := C.capture hs L
  have ha := D.ab'.trans D.bd'
  have hr := C.rs.trans C.sd
  have hl := C.sj.trans C.jl
  dsimp only
  rw [← h.pay_a,Twelve.Frame.entry,← h.pay_b]
  refine lt_of_lt_of_le ?_ ((C.norm_at_three hs L).trans (add_le_add_left ?_ _))
  · apply mul_lt_mul_of_pos_left _ (sub_pos.mpr hl)
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (sqrt_lt_sqrt (mul_pos (D.cash_pos ha) C.first_weight).le
        (mul_lt_mul_of_pos_right (D.strict_cash D.ra D.ab' D.bd') C.first_weight))
        (pow_pos (C.mean_pos hr) 2)) (C.span_pos hr)
  · apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr (C.rs.trans hl)).le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (D.cash_falls (D.bc.trans D.cs) D.sd) C.next_weight.le))
      (sq_nonneg _)) (C.span_pos C.sd).le

end
end SPR.N9.Pole44.Chart
