import SPR.N8.Infinity.ThirdBound

/-!
# Eliminating the outer product from the third coefficient

In an inequality x² < 12x + D with D > 0 one can decrease x all the
way to zero. This preserves the common term FH in the two occurrences
and avoids any division by a variable that can become small.
-/

namespace SPR.N8.Infinity.Model

noncomputable section

private theorem decrease {x y D : ℝ} (hd : 0 < D) (hy : 0 ≤ y) (h : y ≤ x)
    (hx : x ^ 2 < 12 * x + D) : y ^ 2 < 12 * y + D := by
  rcases le_total y 12 with h' | h'
  · nlinarith only [hd,mul_le_mul_of_nonneg_right h' hy]
  · nlinarith only [hx,mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ x+y-12 by linarith only [h,h',hy])]

variable (M : Model) {e : ℝ}

private def rest (a p q h e b : ℝ) :=
  8 * q * b ^ 3 + (2 * (a + p) + 2 * e * h) * (4 * b + 6 * h) * b ^ 2 + (a * p) ^ 2 +
    (a ^ 2 + 4 * a * p + p ^ 2) * (h ^ 2 + 2 * b * h) + 4 * (e - 1) * a * p * (a + p) * h

private theorem reduced (he : 1 ≤ e) (hn : -(e - 1) * M.chart.H ≤ M.n) :
    let c := M.chart
    (c.w ^ 2 * c.Q ^ 2) ^ 2 < 12 * (c.w ^ 2 * c.Q ^ 2) + rest c.A c.P c.Q c.H e 1 := by
  let c := M.chart
  have ha := c.ap
  have hp := c.pp
  have hq := c.qp
  have hh := c.hp
  have hw := c.w_pos
  have he' : 0 < e := zero_lt_one.trans_le he
  have hd := sub_nonneg.mpr he
  apply decrease (x := c.F*c.H) (by unfold rest; positivity) (by positivity)
  · have hl := mul_le_mul_of_nonneg_right c.w_product.le (sq_nonneg c.Q)
    rw [pow_two c.Q,mul_mul_mul_comm c.h,c.HQ,c.FQ,mul_comm c.H] at hl
    rw [← pow_two c.Q] at hl
    exact hl
  · have hl := M.reduced_third hn
    have hu := M.upper_third he hn
    unfold rest
    dsimp only [c] at *
    linarith only [hl,hu,M.chart.qf]

/-- Either value e=1 or e=2 gives a necessary strict cubic test. -/
theorem third_test (he : 1 ≤ e) (hn : -(e - 1) * M.chart.H ≤ M.n) :
    let c := M.chart
    c.w ^ 4 < (2 * (1 + c.α) * c.k + (2 + 2 * e) * c.w) * (4 * c.J + 6 * c.w) * c.J ^ 2+
      8 * c.J ^ 3 * (1 - c.w) + c.α ^ 2 * c.k ^ 4 + (1 + 4 * c.α + c.α ^ 2) * c.k ^ 2 *
      (c.w ^ 2 + 2 * c.J * c.w)+
      4 * (e - 1) * c.α * (1 + c.α) * c.k ^ 3 * c.w := by
  let c := M.chart
  have ha := c.ap
  have hp := c.pp
  have hq := c.qp
  have hh := c.hp
  have hw := c.w_pos
  have hj := c.J_pos
  have he' : 0 < e := zero_lt_one.trans_le he
  have hd := sub_nonneg.mpr he
  have hb : 1 ≤ c.J*c.Q := by rw [c.JQ]; exact c.sum_gt.le
  have hu : c.H ≤ c.w*c.Q := by
    rw [← c.HQ]
    exact mul_le_mul_of_nonneg_right c.w_lower.le hq.le
  dsimp only
  apply lt_of_mul_lt_mul_right _ (pow_pos hq 4).le
  calc
    _ = (c.w^2*c.Q^2)^2 := by ring
    _ < _ := M.reduced he hn
    _ ≤ 12*(c.w^2*c.Q^2)*(c.J*c.Q)^2 +
        rest c.A c.P c.Q (c.w*c.Q) e (c.J*c.Q) := by
      apply add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))
      unfold rest
      gcongr
    _ = _ := by rw [← c.AP,← c.PQ]; unfold rest; dsimp only [c]; ring

end
end SPR.N8.Infinity.Model
