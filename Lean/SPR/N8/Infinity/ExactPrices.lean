import SPR.N8.Infinity.WindowMap

/-!
# Exact projective window inequalities

The cubic is evaluated at the moving position, the quartic at the
fixed endpoint. Their homogeneous denominators are therefore different.
The right comparison additionally carries the fourth power of the
abscissa, which changes the denominator factors to Q-oμ and Q-o.
-/

namespace SPR.N8.Infinity.Model

open Layout Set

noncomputable section

variable (M : Model) {x y z w u : ℝ}

/-- The mixed product uses the same common constant as both low sheets. -/
theorem mixed (he : x + y ≠ 0) (hf : z + w ≠ 0) :
    M.lo M.v * (third M.chart x y * fourth M.chart z w) =
      ((x + y) ^ 3 * (z + w) ^ 4) * (M.M * (M.h (M.atXY x y) * M.t (M.atXY z w))) := by
  have hh := M.second he
  have ht := M.lower hf
  rw [Form] at hh ht
  rw [M.at_v,mul_assoc M.M,mul_mul_mul_comm (M.h M.v),← hh,← ht]
  ac_rfl

/-- The entire left window, including v. -/
theorem exact_left (hu : u ∈ Ico (0 : ℝ) 1) :
    let c := M.chart
    third c c.P u * fourth c c.P 1 * (c.P + u) ^ 4 < M.L₁ c.P u * (c.P + 1) ^ 4 := by
  let c := M.chart
  have he := add_pos_of_pos_of_nonneg c.pp hu.1
  have hf := add_pos c.pp zero_lt_one
  have hp := M.left _ (M.inside_left hu)
  apply lt_of_mul_lt_mul_left _ M.v_pos_lo.le
  dsimp only
  rw [← mul_assoc,← mul_assoc (M.lo M.v) (M.L₁ _ _),M.mixed he.ne' hf.ne',
    M.p_read,← M.transform₁ he.ne']
  convert mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hp (pow_pos he 7))
    (pow_pos hf 4) using 1
  dsimp only [c]
  rw [show 7 = 3+4 by rfl,pow_add]
  ac_rfl

private theorem scaled_right {x y a b A B v l r : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hv : 0 < v)
    (ha : x ^ 4 * a ^ 4 = v ^ 4 * A ^ 4) (hb : y ^ 4 * b ^ 4 = v ^ 4 * B ^ 4)
    (h : l * a ^ 4 < r * b ^ 4) :
    x ^ 3 * y ^ 4 * l * A ^ 4 < x ^ 7 * r * B ^ 4 := by
  apply lt_of_mul_lt_mul_left _ (pow_pos hv 4).le
  rw [mul_left_comm _ _ (A^4),mul_left_comm _ _ (B^4),← ha,← hb]
  convert mul_lt_mul_of_pos_left h (mul_pos (pow_pos hx 7) (pow_pos hy 4)) using 1
  · ring
  · ring

/-- The entire right window, with the fourth-power growth loss. -/
theorem exact_right (hu : u ∈ Ico (0 : ℝ) 1) :
    let c := M.chart
    third c c.Q (-u) * fourth c c.Q (-1) * (c.Q - c.o * u) ^ 4 <
      M.L₀ c.Q (-u) * (c.Q - c.o) ^ 4 := by
  let c := M.chart
  have he : 0 < c.Q + -u := sub_pos.mpr (hu.2.trans c.oq)
  have hf : 0 < c.Q + -1 := sub_pos.mpr c.oq
  have hp := M.right _ (M.inside_right hu)
  have ha := M.scaled_fourth he.ne'
  have hb := M.scaled_fourth hf.ne'
  rw [M.q_read,mul_neg_one,← sub_eq_add_neg] at hb
  rw [mul_neg,← sub_eq_add_neg _ (c.o*u)] at ha
  apply lt_of_mul_lt_mul_left _ M.v_pos_lo.le
  dsimp only
  rw [← mul_assoc,← mul_assoc (M.lo M.v) (M.L₀ _ _),M.mixed he.ne' hf.ne',
    M.q_read,← M.transform₀ he.ne']
  exact scaled_right he hf M.v_pos ha hb hp

end
end SPR.N8.Infinity.Model
