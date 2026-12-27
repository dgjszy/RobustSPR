import SPR.N9.SecPair.Fall

/-!
# Decreasing a multiplier at a sign crossing
-/
namespace SPR.N9.SecPair
noncomputable section

namespace Down
variable {F G : Jet} (h : Down F) (P : Span) (b : Bool)
include h

theorem bound (k : Crosses G) :
    P.dd b (F*G) ≤ val F b * P.dd b G := by
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ (pow_pos P.pos 2)
  cases b
  · rw [P.cost_left]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.falls)
      k.high).trans (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos P.pos.le (h.slope false)) k.low))
  · rw [P.cost_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.falls) k.low)
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos P.pos.le (h.slope true)) k.high)

theorem strict (hf : val F true < val F false)
    (hl : val G false < 0) (hr : 0 < val G true) :
    P.dd b (F*G) < val F b * P.dd b G := by
  apply sub_neg.mp
  apply neg_of_mul_neg_right _ (pow_pos P.pos 2).le
  cases b
  · rw [P.cost_left]
    exact sub_neg.mpr ((mul_neg_of_neg_of_pos (sub_neg.mpr hf) hr).trans_le
      (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos P.pos.le (h.slope false)) hl.le))
  · rw [P.cost_right]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hf) hl)
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos P.pos.le (h.slope true)) hr.le)
end Down

end
end SPR.N9.SecPair
