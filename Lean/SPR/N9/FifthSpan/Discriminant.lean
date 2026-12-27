import SPR.N9.RentDrop.Ratio

/-!
# Removing the height by a single square

The parameters H, Z, A are distances h−τ, h−β, γ−h.
The certificate for the price J is quadratic, with no square root in the statement.
-/
namespace SPR.N9.FifthSpan
noncomputable section

variable {K Q μ H Z A V J : ℝ}

/-- Prices allowed by the cost of the two contacts. -/
def permits (K Q μ J : ℝ) := (K - μ) ^ 2 ≤ 4 * (2 * Q + J) * (K - μ - J)

theorem square (hq : 0 < Q) (hj : 0 ≤ J) (ht : permits K Q μ J) (H A : ℝ) :
    J * (H + A) * (H - A) ≤ (K - μ) * H * (H - A) + 2 * Q * A ^ 2 := by
  have hm : 0 < 4 * (2 * Q + J) := by positivity
  apply le_of_mul_le_mul_left _ hm
  unfold permits at ht
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg H),
    sq_nonneg ((K - μ) * H - 2 * (2 * Q + J) * A)]

theorem span (hq : 0 < Q) (hj : 0 ≤ J) (ht : permits K Q μ J)
    (hz : 0 < Z) (ha : 0 < A) (hc : 2 * A ^ 2 < (H - A) * Z)
    (hp : K * (H - V) + Q * Z < μ * H) :
    J * (H + A) < K * V := by
  have hh := pos_of_mul_pos_left ((by positivity : 0 < 2 * A ^ 2).trans hc) hz.le
  apply lt_of_mul_lt_mul_right _ hh.le
  apply (square hq hj ht H A).trans_lt
  linarith only [mul_lt_mul_of_pos_right hp hh,mul_lt_mul_of_pos_left hc hq]

end
end SPR.N9.FifthSpan
