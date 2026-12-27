import SPR.N8.Long33.Residues

/-!
# Closing the long interval on both words
-/

namespace SPR.N8.Tail33

noncomputable section

open Lane33

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem readings (h : R.Steep) (hv : 1 ≤ R.χ R.v) (hx : 1 ≤ R.χ 1)
    (hy : 1 ≤ R.χ R.y) : H.poles.Readings := by
  constructor
  · rw [R.scene_E, R.scene_L]
    change R.left / (R.E - R.g) + R.right / (R.E + R.L) ≤ 1
    rw [show R.E - R.g = R.h - R.v by unfold Frame.E Frame.g; ring,
      show R.E + R.L = R.l - R.v by unfold Frame.E Frame.L; ring]
    exact H.v_price hv
  · rw [R.scene_price, R.scene_L]
    change 1 + R.m * _ ≤ R.left / (R.z - R.g) + R.right / (R.z + R.L)
    rw [show R.z - R.g = R.h - 1 by unfold Frame.z Frame.g; ring,
      show R.z + R.L = R.l - 1 by unfold Frame.z Frame.L; ring]
    exact H.x_price hx
  · rw [H.recover, R.scene_n]
    exact H.intercept_gt h
  · rw [H.parts]
    exact (mul_le_mul_of_nonneg_left H.j_bound H.Dp.le).trans_lt
      (H.y_transfer hy (H.intercept_bound h))

/-- A nonincreasing angle at the two last observations, with gain at least
one at the three earlier observations, forces the short interval. -/
theorem short (h : R.Steep) (hv : 1 ≤ R.χ R.v) (hx : 1 ≤ R.χ 1)
    (hy : 1 ≤ R.χ R.y) : R.C < 1 := by
  by_contra! hl
  exact H.poles.exclude (H.scene_valid hl) (H.readings h hv hx hy)

end Valid

end
end SPR.N8.Tail33
