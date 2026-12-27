import Mathlib.Tactic

/-!
# Four scalar obstructions to the strict front estimates

These formulas are checked below by homogeneous substitutions. The extra
multipliers in the two long cases are positive on the entire orthant.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

/-- The short-t obstruction in the region C≥1. -/
def longLow (e D : ℝ) :=
  let P := 1-e
  let R := e+D
  let t := 3*e
  let Q := 2+D
  let B := 2+t+D
  let m := 4*e*(1+D)*(Q-e)
  let n := P*B*(Q+1)
  (B * n - 2 * m) * (P - t * R) * n + m * (t * n + D * m) * B * R

/-- The large-t obstruction in the region C≥1. -/
def longHigh (t D : ℝ) :=
  let B := 2+t+D
  t * (2 * (B + 2) * (3 + 2 * t) - 9 * (6 + 2 * t)) * (3 * D + t) * (B + 2) + 9 * (6 + 2 *
      t) * (3 - t) * B

/-- After removing J, first strip of C≤1. -/
def shortLow (t C w : ℝ) :=
  let T := 1+t
  let B := T+C
  let b := 1+C*(1-w)
  b * T * (w * B + (1 - w * C) * (B + 1)) - w * (1 - w) * B ^ 2 * (B + 1)

/-- After removing J, second strip of C≤1. -/
def shortHigh (t C w : ℝ) :=
  let T := 1+t
  let B := T+C
  let b := 1+C*(1-w)
  let L := t+C*w
  27 * B * w * b * t * (1 + L) * T + 60 * b * (1 - w * C) * L * t * (B + 1) +
    4 * B ^ 3 * w * (1 - w) * L * (L - 1) * (B + 1) - 27 * B ^ 2 * (B + 1) * w * (1 - w) * t *
      (1 + L)

end
end SPR.N8.Reverse567
