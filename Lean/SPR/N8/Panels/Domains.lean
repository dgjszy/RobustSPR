import SPR.N8.Panels.Invert

/-!
# Coverage of all nondegenerate and shared chart edges
-/

namespace SPR.N8.Panels

noncomputable section


namespace Panel

variable {z y : ℝ} (hz : 0 < z) (hy : 0 < y)
include hz hy

theorem leftA (hl : z < 1 / 3) (he : y < z) : A.InChart z y := by
  have hp : 0 < 1 - 3 * z := by linarith
  have h₁ := div_pos (show 0 < 3 * z by positivity) hp
  have h₂ := div_pos hy (sub_pos.mpr he)
  refine enter A h₁.le h₂.le hz ?_ ?_
  all_goals
    dsimp only
    rw [div_eq_iff (by positivity)]
    field_simp (disch := first | positivity | linarith)
    ring

omit hy in
theorem leftB (hl : z < 1 / 3) (he : z ≤ y) (ht : (2 + z) * y < 1) :
    B.InChart z y := by
  have hp : 0 < 1 - 3 * z := by linarith
  have h₁ := div_pos (show 0 < 3 * z by positivity) hp
  have h₂ := div_nonneg (sub_nonneg.mpr he) (sub_pos.mpr ht).le
  refine enter B h₁.le h₂ hz ?_ ?_
  all_goals
    dsimp only
    rw [div_eq_iff (by positivity)]
    field_simp (disch := first | positivity | linarith)
    ring

theorem middleC (hl : 1 / 3 ≤ z) (hm : z < 1) (ht : (2 + z) * y < 1) :
    C.InChart z y := by
  have hp : 0 < 3 - 3 * z := by linarith
  have h₁ := div_nonneg (show 0 ≤ 3 * z - 1 by linarith) hp.le
  have h₂ := div_pos (mul_pos (show 0 < 2 + z by positivity) hy) (sub_pos.mpr ht)
  refine enter C h₁ h₂.le hz ?_ ?_
  all_goals
    dsimp only
    rw [div_eq_iff (by positivity)]
    field_simp (disch := first | positivity | linarith)
    ring

theorem middleD (hm : 1 ≤ z) (ht : (2 + z) * y < 1) : D.InChart z y := by
  have h₂ := div_pos (mul_pos (show 0 < 2 + z by positivity) hy) (sub_pos.mpr ht)
  refine enter D (sub_nonneg.mpr hm) h₂.le hz ?_ ?_
  · dsimp only
    ring
  · dsimp only
    rw [div_eq_iff (by positivity)]
    field_simp (disch := first | positivity | linarith)
    ring

omit hy in
private theorem right (ht : 1 ≤ (2 + z) * y) :
    0 ≤ y - 1 / (2 + z) ∧ (1 + (2 + z) * (y - 1 / (2 + z))) / (2 + z) = y := by
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm]))
  · field_simp
    ring

omit hy in
theorem rightE (hm : z < 1) (ht : 1 ≤ (2 + z) * y) : E.InChart z y := by
  have h₁ := div_pos hz (sub_pos.mpr hm)
  refine enter E h₁.le (right hz ht).1 hz ?_ (right hz ht).2
  dsimp only
  rw [div_eq_iff (by positivity)]
  field_simp (disch := first | positivity | linarith)
  ring

omit hy in
theorem rightF (hm : 1 ≤ z) (hl : z < 9 / 4) (ht : 1 ≤ (2 + z) * y) :
    F.InChart z y := by
  have hp : 0 < 9 - 4 * z := by linarith
  have h₁ := div_nonneg (show 0 ≤ 4 * z - 4 by linarith) hp.le
  refine enter F h₁ (right hz ht).1 hz ?_ (right hz ht).2
  dsimp only
  rw [div_eq_iff (by positivity)]
  field_simp (disch := first | positivity | linarith)
  ring

omit hy in
theorem rightG (hl : 9 / 4 ≤ z) (ht : 1 ≤ (2 + z) * y) : G.InChart z y := by
  refine enter G (sub_nonneg.mpr hl) (right hz ht).1 hz ?_ (right hz ht).2
  dsimp only
  ring

end Panel

end
end SPR.N8.Panels
