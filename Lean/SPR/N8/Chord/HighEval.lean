import SPR.N8.Chord.HighTable
import SPR.N8.Chord.Targets

/-!
# Clearing the high-ratio expression

Read the exponent table at the actual positive arguments. The algebra
checks all terms including the denominators of the slope equations.
-/

namespace SPR.N8.Back.High

open Certificate.Sparse

noncomputable section

variable (A w c u v r m f : ℝ)

/-- Rational substitution in the original expression. -/
def test :=
  let L := 1/c^2
  let Y := L/w^2
  let H := Y/u^2
  let X := H/v^2
  let R := r^2
  let p := m*R/X/Y
  let T := A*p
  let J := H*L*R/(A*p^2*X^2)
  high A T H L X Y R (J / f / f) f

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
-- Simultaneous normalization of the 19 integer terms and the Laurent expression.
/-- Exact relationship between the table and the rational target. -/
theorem identity (ha : 0 < A) (hw : 0 < w) (hc : 0 < c) (hu : 0 < u)
    (hv : 0 < v) (hr : 0 < r) (hm : 0 < m) (hf : 0 < f) :
    value 8 (point A w c u v r m f) terms =
      A ^ 2 * w ^ 10 * c ^ 12 * u ^ 4 * v ^ 2 * r ^ 4 * m ^ 3 * f ^ 2 * test A w c u v r m f := by
  norm_num [terms,value,mono,row,point]
  unfold test high forward backward
  dsimp only
  field_simp
  ring

/-- The table implies the target inequality on the full parameter range. -/
theorem nonneg (ha : 1 ≤ A) (hw : 1 ≤ w) (hc : 1 ≤ c) (hu : 1 ≤ u)
    (hv : 1 ≤ v) (hr : 1 ≤ r) (hm : 1 ≤ m) (hf : 1 ≤ f) :
    0 ≤ test A w c u v r m f := by
  have h := valid _ (point_ge ha hw hc hu hv hr hm hf)
  rw [identity A w c u v r m f (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

end
end SPR.N8.Back.High
