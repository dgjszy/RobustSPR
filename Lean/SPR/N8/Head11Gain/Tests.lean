import SPR.N8.Head11Gain.Seven

/-!
# Two Bernstein expansions in the square root of the weak - root ratio
-/

namespace SPR.N8.Head11Gain

noncomputable section

/-- Two degree-six tests after lowering c to (1+w)/2. -/
def test (w : ℝ) (first : Bool) :=
  ((1 + w) ^ 2 - 2 * w ^ 2 * (1 + w) - 4 * w ^ 4) * (1 - w ^ 2)-
    (if first then 2 * (1 + w - 2 * w ^ 2) else 1 + w) * (1 - 2 * w ^ 2)

theorem test_0 {w : ℝ} (hl : 271 / 500 ≤ w) (hr : w ≤ 355 / 500) :
    0 ≤ test w true := by
  let u := 500 * w - 271
  let v := 355 - 500 * w
  have hu : 0 ≤ u := by unfold u;linarith
  have hv : 0 ≤ v := by unfold v;linarith
  have he : 42000 ^ 6 * test w true =
      1602532748187500 * u ^ 6+
      10551705815325000 * u ^ 5 * v ^ 1+
      26574909066412500 * u ^ 4 * v ^ 2+
      32279434166710000 * u ^ 3 * v ^ 3+
      19195838003356500 * u ^ 2 * v ^ 4+
      4669863407816520 * u ^ 1 * v ^ 5+
      129128764021484 * v ^ 6 := by
    simp only [test, if_true]
    unfold u v
    ring
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 42000 ^ 6 by norm_num)
  rw [he]
  positivity

theorem test_1 {w : ℝ} (hl : 271 / 500 ≤ w) (hr : w ≤ 355 / 500) :
    0 ≤ test w false := by
  let u := 500 * w - 271
  let v := 355 - 500 * w
  have hu : 0 ≤ u := by unfold u;linarith
  have hv : 0 ≤ v := by unfold v;linarith
  have he : 42000 ^ 6 * test w false =
      1641790248187500 * u ^ 6+
      8402301815325000 * u ^ 5 * v ^ 1+
      21385155366412500 * u ^ 4 * v ^ 2+
      32264506006710000 * u ^ 3 * v ^ 3+
      28306247495356500 * u ^ 2 * v ^ 4+
      13159017071816520 * u ^ 1 * v ^ 5+
      2494036976021484 * v ^ 6 := by
    simp only [test, Bool.false_eq_true, if_false]
    unfold u v
    ring
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 42000 ^ 6 by norm_num)
  rw [he]
  positivity

end
end SPR.N8.Head11Gain
