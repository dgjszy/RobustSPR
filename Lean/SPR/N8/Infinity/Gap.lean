import SPR.N8.Infinity.Volume

/-!
# Projective image of the actual first width

The width may have degree four. For octics the fourth coefficient
vanishes. A reflected nonic can need all five terms, which have
the same monotonicity on the comparison interval.
-/

namespace SPR.N8.Infinity.Model

open Polynomial Layout

noncomputable section

variable (M : Model) {x y : ℝ}

/-- The positive scaling of the width after dividing by the common value. -/
def scale := M.W * (M.v-M.i)^2 * (M.ρ-M.v) / M.lo M.v

theorem scale_pos : 0 < M.scale :=
  div_pos (mul_pos (mul_pos M.weight (sq_pos_of_pos (sub_pos.mpr M.iv)))
    (sub_pos.mpr M.vr)) M.v_pos_lo

/-- Ordinary width with its two input variables homogenized. -/
def D₄ (x y : ℝ) :=
  (x+y) * lift3 M.D M.v M.i x y + M.D.coeff 4 * (M.v*x + M.i*y)^4

theorem eval4 {P : ℝ[X]} (hd : P.natDegree ≤ 4) (z : ℝ) :
    P.eval z = P.coeff 0 + P.coeff 1 * z + P.coeff 2 * z ^ 2 +
      P.coeff 3 * z ^ 3 + P.coeff 4 * z ^ 4 := by
  rw [eval_eq_sum_range' (show P.natDegree < 5 by omega)]
  simp [Finset.sum_range_succ]

theorem transform_g (he : x + y ≠ 0) :
    (x + y) ^ 3 * M.g (M.atXY x y) =
      (-(M.v - M.i) ^ 2 * (M.ρ - M.v)) * (x * y * (x + M.chart.O * y)) := by
  have hi : Form (x+y) 1 (M.i - M.atXY x y) (-(M.v-M.i)) x := by
    rw [Form,pow_one,atXY]
    field_simp
    ring
  have hv : Form (x+y) 1 (M.v - M.atXY x y) (M.v-M.i) y := by
    rw [Form,pow_one,atXY]
    field_simp
    ring
  have hf := (hi.mul hv).mul (M.revlin he M.vr.ne')
  rw [pow_two (M.v-M.i),← neg_mul]
  exact hf

theorem transform_width (he : x + y ≠ 0) :
    (x + y) ^ 4 * M.D.eval (M.atXY x y) = M.D₄ x y := by
  rw [D₄,eval4 M.degD,atXY,lift3]
  field_simp

/-- The gap between the two normalized seventh-degree expressions. -/
theorem identity (he : x + y ≠ 0) :
    M.L₀ x y - M.L₁ x y = M.scale * (x * y * (x + M.chart.O * y)) * M.D₄ x y := by
  apply mul_left_cancel₀ M.v_pos_lo.ne'
  rw [mul_sub,← M.transform₀ he,← M.transform₁ he,← mul_sub,← neg_sub,M.gap]
  have hg := M.transform_g he
  have hw := M.transform_width he
  have hs : M.lo M.v * M.scale = M.W * (M.v-M.i)^2 * (M.ρ-M.v) :=
    mul_div_cancel₀ _ M.v_pos_lo.ne'
  rw [← mul_assoc (M.lo M.v),← mul_assoc (M.lo M.v),hs,← hw]
  calc
    _ = -M.W * ((x+y)^3*M.g (M.atXY x y)) * ((x+y)^4*M.D.eval (M.atXY x y)) := by
      rw [show 7 = 3+4 by rfl,pow_add]
      ring
    _ = _ := by rw [hg]; ring

/-- On the reversed ray the width decreases with the reciprocal parameter. -/
theorem D₄_decreasing {u w : ℝ} (huw : u ≤ w) (hw : w < 1) :
    M.D₄ 1 (-w) ≤ M.D₄ 1 (-u) := by
  have hy : 0 ≤ 1 + -w := by linarith
  have hx : 1 + -w ≤ 1 + -u := by linarith
  have h₁ : 0 ≤ M.v*1 + M.i*(-w) := by
    nlinarith only [M.iv,mul_nonneg M.i_pos.le hy]
  have h₂ : M.v*1 + M.i*(-w) ≤ M.v*1 + M.i*(-u) := by
    exact add_le_add_right (mul_le_mul_of_nonneg_left (neg_le_neg huw) M.i_pos.le) _
  have hv := hy.trans hx
  have hz := h₁.trans h₂
  have h₀ := M.nonneg 0
  have h₃ := M.nonneg 1
  have h₄ := M.nonneg 2
  have h₅ := M.nonneg 3
  have h₆ := M.nonneg 4
  dsimp only [D₄,lift3]
  gcongr

end
end SPR.N8.Infinity.Model
