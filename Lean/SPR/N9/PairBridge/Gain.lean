import SPR.N9.PairBridge.Tests

/-!
# Bounds on the physical gain from one quartic width
-/
namespace SPR.N9.PairBridge
noncomputable section

open Polynomial SecPair PairJet TwinFee RightEven RightPair PairWidth

namespace Desk
variable (P : Frame)

def omega (D : ℝ[X]) (ξ K : ℝ) :=
  D.eval P.q / (P.q * (P.q - ξ) * (P.q - K))

def gain (D : ℝ[X]) (ξ K : ℝ) := omega P D ξ K / P.q
def upper (A : ℝ) := (P.d * A / P.g^2 + (P.q - P.g)) / P.V

/-- One set of physical parameters, including the price at the third
true upper even root. -/
structure OddData (D : ℝ[X]) (ξ K A : ℝ) : Prop where
  coeff : PositiveCoeffs D
  degree : D.natDegree ≤ 4
  lead : D.coeff 4 = 1
  low : 0 < ξ
  start : ξ ≤ P.i
  mid : P.i < K
  high : K < P.g
  cap : D.eval P.g ≤ (P.g - ξ) * (P.g - K) * A

theorem gp : 0 < P.g := P.low.trans (P.αi.trans (P.iY.trans P.Yg))

namespace OddData
variable {P : Frame} {D : ℝ[X]} {ξ K A : ℝ} (h : OddData P D ξ K A)
include h

theorem upper_bound : gain P D ξ K ≤ upper P A := by
  rw [gain,div_le_iff₀ P.qp]
  refine (ceiling h.coeff h.degree h.lead (gp P) (P.gp.trans P.lt)
    h.low h.mid.le (h.start.trans_lt h.mid) h.high h.cap).trans_eq ?_
  unfold upper Frame.V Frame.d
  ring

theorem dominates {x : ℝ} (hx : 0 < x) : x^4 ≤ D.eval x := by
  have hd := h.degree
  rw [eval_eq_sum_range' (show D.natDegree < 5 by omega)]
  norm_num [Finset.sum_range_succ,h.lead]
  linarith only [h.coeff 0,mul_nonneg (h.coeff 1) hx.le,
    mul_nonneg (h.coeff 2) (sq_nonneg x),mul_nonneg (h.coeff 3) (pow_pos hx 3).le]

theorem gain_bound : 1 + P.i / P.V ≤ gain P D ξ K := by
  have hq := P.qp
  have hv := P.Vp
  have hk := sub_pos.mpr (h.high.trans (P.gp.trans P.lt))
  have hx := sub_pos.mpr (h.start.trans_lt (P.ip.trans P.lt))
  rw [show 1 + P.i / P.V = P.q / P.V by
    field_simp
    unfold Frame.V
    ring]
  unfold gain omega
  field_simp
  have hm := mul_le_mul (sub_le_self P.q h.low.le)
    (show P.q - K ≤ P.V by unfold Frame.V; linarith only [h.mid]) hk.le hq.le
  linarith only [mul_le_mul_of_nonneg_left hm (pow_pos hq 3).le,
    mul_le_mul_of_nonneg_right (h.dominates hq) hv.le]

end OddData
end Desk

end
end SPR.N9.PairBridge
