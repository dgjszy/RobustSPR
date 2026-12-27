import Mathlib.Tactic

/-!
# Two positive binary forms for the large-p case
-/

namespace SPR.N9.Billing

noncomputable section


/-- The loss multiplier written solely in terms of the square root of the low share. -/
def coeff (x : ℝ) := 2 + x ^ 2 + (3 - 2 * x ^ 2) * (2 * x + x ^ 2) / 4

theorem bottom (x : ℝ) (hx : 0 ≤ x) (ht : x ≤ 5 / 7) :
    0 ≤ (1 + 2 * x) * ((1 - x ^ 2) * (7 / 4 - 2 * x) + x ^ 2 * (2 * x - (1 - x ^ 2))) -
      (coeff x - 1) * 2 * x ^ 2 * (1 - x ^ 2) := by
  let X := 7 * x
  let Z := 5 - 7 * x
  have hp : 0 ≤ X := by unfold X; positivity
  have hq : 0 ≤ Z := by unfold Z; linarith
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 4 * 35 ^ 8 by norm_num)
  calc
    0 ≤ 2176272 * X ^ 8 + 2336886 * X ^ 7 * Z + 80363711 * X ^ 6 * Z ^ 2 +
      5000000 * X ^ 6 * (X - 2 * Z) ^ 2 + 897594642 * X ^ 5 * Z ^ 3 + 2001269515 * X ^ 4 * Z ^ 4 +
      2123161082 * X ^ 3 * Z ^ 5 + 1199902151 * X ^ 2 * Z ^ 6 + 347535146 * X * Z ^ 7 +
      40353607 * Z ^ 8 := by
        positivity
    _ = _ := by unfold X Z coeff; ring

theorem middle (x : ℝ) (hx : 7 / 10 ≤ x) (ht : x ≤ 8 / 9) :
    0 ≤ (1 + 2 * x) * (3 / 4 + x ^ 2) - (coeff x - 1) * 2 * x ^ 2 := by
  let X := 90 * x - 63
  let Z := 80 - 90 * x
  have hp : 0 ≤ X := by unfold X; linarith
  have hq : 0 ≤ Z := by unfold Z; linarith
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 4 * 1530 ^ 6 by norm_num)
  calc
    0 ≤ 19075000000 * X ^ 6 + 1282217400000 * X ^ 5 * Z + 6364011240000 * X ^ 4 * Z ^ 2 +
      12780352692000 * X ^ 3 * Z ^ 3 + 12739694466600 * X ^ 2 * Z ^ 4 +
      6293990394720 * X * Z ^ 5 + 1233876330396 * Z ^ 6 := by positivity
    _ = _ := by unfold X Z coeff; ring

end
end SPR.N9.Billing

