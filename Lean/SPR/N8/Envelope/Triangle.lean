import Mathlib.Tactic

/-!
# Two fixed polynomial inequalities on the small triangle
-/

namespace SPR.N8.Envelope

noncomputable section

namespace Triangle

def K (z d : ℝ) := 4 * (1 + z) + (z + d)
def J (z d : ℝ) := 4 * (1 + z) * (1 - z) - (z + d) ^ 2
def term (z d : ℝ) := (1 - d) * (z + d) ^ 2 * J z d * (4 * K z d - J z d)
def first (z d : ℝ) := term z d - 3 * z * d * (K z d) ^ 2 * (1 + z + d)
def second (z d : ℝ) := term z d - 3 * z * d * K z d * (1 + z) * (K z d + d * (z * K z d + J z d))

def den (u v : ℝ) := 9 * (1 + u + v)

variable {u v : ℝ}

set_option maxHeartbeats 6000000 in
-- Expand the whole cleared numerator before checking its sign.
set_option maxRecDepth 6000 in
/-- Clear denominators on the positive orthant. -/
theorem checkFirst (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ first (8 * u / den u v) (4 * v / den u v) := by
  have hp : 0 < den u v := by unfold den; positivity
  dsimp only [first, term, J, K]
  field_simp
  ring_nf
  unfold den
  ring_nf
  positivity

set_option maxHeartbeats 12000000 in
-- Expand the whole cleared numerator before checking its sign.
set_option maxRecDepth 12000 in
/-- Elevate the second numerator to degree thirteen. -/
theorem checkSecond (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ second (8 * u / den u v) (4 * v / den u v) := by
  have hp : 0 < den u v := by unfold den; positivity
  dsimp only [second, term, J, K]
  field_simp
  ring_nf
  apply nonneg_of_mul_nonneg_right _ (pow_pos hp 6)
  unfold den
  ring_nf
  positivity

/-- The complementary region handles equality at 8/9. -/
theorem bounds {z d : ℝ} (hz : 0 < z) (hd : 0 < d) (ht : z + 2 * d < 8 / 9) :
    0 ≤ first z d ∧ 0 ≤ second z d := by
  let r := 8 - 9 * z - 18 * d
  have hr : 0 < r := by unfold r; linarith only [ht]
  let u := 9 * z / r
  let v := 18 * d / r
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hh : den u v = 72 / r := by
    dsimp only [den, u, v]
    field_simp
    unfold r
    ring
  have ha : 8 * u / den u v = z := by rw [hh]; unfold u; field_simp; norm_num
  have hb : 4 * v / den u v = d := by rw [hh]; unfold v; field_simp; norm_num
  simpa only [ha, hb] using And.intro (checkFirst hu hv) (checkSecond hu hv)

end Triangle

end
end SPR.N8.Envelope
