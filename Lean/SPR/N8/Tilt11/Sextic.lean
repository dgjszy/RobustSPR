import SPR.N8.Tilt11.Frame

/-!
# The short interval estimate by two Bernstein expansions
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Tilt

private theorem sextic {u : ℝ} (hu : 0 < u) (ht : u ≤ 3 / 4) :
    0 ≤ 40 * (5 - u - 4 * u ^ 2) * (9 + 4 * u) ^ 2 -
      7 * ((5 - u - 4 * u ^ 2) * (9 + 4 * u) + 20 * u) ^ 2 := by
  rcases le_total u (1 / 2) with h|h
  · have he : 0 ≤ 1 - 2 * u := by linarith
    linarith only [show 0 ≤ 129600 * (1 - 2 * u) ^ 6 +
          509760 * (2 * u) * (1 - 2 * u) ^ 5 +
          698128 * (2 * u) ^ 2 * (1 - 2 * u) ^ 4 +
          409152 * (2 * u) ^ 3 * (1 - 2 * u) ^ 3 +
          165024 * (2 * u) ^ 4 * (1 - 2 * u) ^ 2 +
          105984 * (2 * u) ^ 5 * (1 - 2 * u) +
          30352 * (2 * u) ^ 6 by positivity]
  · have he : 0 ≤ 4 * u - 2 := by linarith
    have hf : 0 ≤ 3 - 4 * u := by linarith
    linarith only [show 0 ≤ 1942528 * (3 - 4 * u) ^ 6 +
          14091264 * (4 * u - 2) * (3 - 4 * u) ^ 5 +
          42764544 * (4 * u - 2) ^ 2 * (3 - 4 * u) ^ 4 +
          67381248 * (4 * u - 2) ^ 3 * (3 - 4 * u) ^ 3 +
          56756224 * (4 * u - 2) ^ 4 * (3 - 4 * u) ^ 2 +
          23568384 * (4 * u - 2) ^ 5 * (3 - 4 * u) +
          3575808 * (4 * u - 2) ^ 6 by positivity]

theorem parabola {u x : ℝ} (hu : 0 < u) (ht : u ≤ 3 / 4) :
    ((1 + 4 * u / 5) * (1 - u) * x + 2 * u / (9 + 4 * u)) * (1 - 2 * x) ≤ 1 / 7 := by
  let a := (1 + 4 * u / 5) * (1 - u)
  let b := 2 * u / (9 + 4 * u)
  have hp : 0 < a := mul_pos (by positivity) (by linarith)
  have hs : 7 * (a + 2 * b) ^ 2 ≤ 8 * a := by
    unfold a b
    field_simp
    linarith only [sextic hu ht]
  change (a * x + b) * (1 - 2 * x) ≤ _
  apply le_of_mul_le_mul_left _ hp
  linarith only [hs, sq_nonneg (4 * a * x - (a - 2 * b))]

end Tilt

end
end SPR.N8.Tail33
