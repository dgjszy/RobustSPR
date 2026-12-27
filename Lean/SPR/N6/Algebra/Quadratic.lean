import SPR.Common.QuadraticEnvelope

/-! # A positive quadratic block on the high-frequency half-axis -/

namespace SPR.N6

export SPR (quadratic_pos nested_quadratics)

/-- Positive quadratic block plus a nonnegative cubic and quartic on the half-axis. -/
theorem high_block_pos {q0 q1 q2 q3 q4 v : ℝ}
    (h2 : 0 < q2) (hd : 0 < 4 * q0 * q2 - q1 ^ 2)
    (h3 : 0 ≤ q3) (h4 : 0 ≤ q4) (hv : 0 ≤ v) :
    0 < q0 + q1 * v + q2 * v ^ 2 + q3 * v ^ 3 + q4 * v ^ 4 := by
  have hq := quadratic_pos (b := q1) (c := q0) h2 (by nlinarith only [hd]) v
  have h3v := mul_nonneg h3 (pow_nonneg hv 3)
  have h4v := mul_nonneg h4 (pow_nonneg hv 4)
  linarith

end SPR.N6
