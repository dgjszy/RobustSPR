import SPR.N9.TwinFee.Credit
import SPR.N9.RightPair.Factor

/-!
# From the secant cost to an actual bound at the right contact
-/
namespace SPR.N9.TwinFee
noncomputable section

open SecPair RightPair

variable (P : Span) {F : Jet} {J K N W : ℝ}

/-- The linear tail gives its full contribution at both nodes. -/
theorem tangent (h : Price F (1 + P.gap * J) K) (hj : 0 ≤ J)
    (hp : P.p ≤ N) (hq : N ≤ P.q) (hw : P.q < W) :
    P.dd true (P.shift N * (F * (-P.shift W))) ≤
      -toll (N - P.p) (W - P.q) K J P.gap * val F true := by
  have hd := P.pos
  have hb := sub_pos.mpr hw
  have hc := sub_pos.mpr (P.lt.trans hw)
  have hy := h.mul (Price.far P hw) (by positivity) (div_pos hc hb).le
  have hh := hy.apply P hp hq
  rw [val_mul,val_neg,Span.val_shift,Span.high,neg_sub] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  refine hh.trans_eq ?_
  unfold toll
  field_simp
  unfold Span.gap
  ring

end
end SPR.N9.TwinFee
