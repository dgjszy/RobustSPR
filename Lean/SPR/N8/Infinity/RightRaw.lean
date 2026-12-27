import SPR.N8.Infinity.FarFactors

/-!
# Right comparison before normalization by Q

The real residual is estimated using β ≥ o ≥ l. All powers involve
the same right-window parameter, including the zero parameter.
-/

namespace SPR.N8.Infinity.Model

open Set Layout

noncomputable section

variable (M : Model) {t : ℝ}

private theorem right_loss (ht : t ∈ Ico (0 : ℝ) 1) :
    let c := M.chart
    ((c.Q - c.g * t) ^ 2 * (c.Q - M.β * t) * (c.Q - c.o) ^ 4) * ((c.Q - c.J * c.Q * t) *
      (c.Q - c.J * c.Q)) ≤
    ((c.Q - c.T * t) * (c.Q - c.l) * (c.Q - c.C) * (c.Q - c.o * t) ^ 4) * c.Q ^ 2 := by
  let c := M.chart
  have hl := c.lo
  have hb : c.o ≤ M.β := M.ub.1
  have hq := c.oq
  have h₁ := c.one
  have hg := c.gl.trans_le hl
  have ht₀ := ht.1
  have ht₁ := ht.2
  have ho := c.op
  have hy := c.gp
  have h₂ := M.ub.2
  have h₃ := c.topc
  have h₄ := c.topt
  have hj : c.J*c.Q < c.Q := mul_lt_of_lt_one_left c.qp M.J_one
  have hh : c.J*c.Q*t < c.Q := (mul_lt_of_lt_one_right (mul_pos c.J_pos c.qp) ht.2).trans hj
  have hs : c.T ≤ c.J*c.Q := by rw [c.JQ]; linarith
  have he : c.C ≤ c.J*c.Q := by rw [c.JQ]; linarith
  have hgo : 0 ≤ c.Q-c.g*t :=
    sub_nonneg.mpr ((mul_le_of_le_one_right hy.le ht₁.le).trans
      (hg.trans (h₁.trans hq)).le)
  have hbe : 0 ≤ c.Q-M.β*t :=
    sub_nonneg.mpr ((mul_le_of_le_one_right M.bp.le ht₁.le).trans (h₂.trans hq.le))
  have hqo := sub_pos.mpr (h₁.trans hq)
  have hqj := sub_pos.mpr hj
  have hqjt := sub_pos.mpr hh
  have hqt := sub_pos.mpr ((mul_lt_of_lt_one_right c.tp ht₁).trans c.tq)
  have hqc := sub_pos.mpr c.cq
  have hql := sub_pos.mpr (hl.trans_lt (h₁.trans hq))
  have hm := mul_le_of_le_one_right ho.le ht₁.le
  have hqo' := sub_pos.mpr (hm.trans_lt (h₁.trans hq))
  calc
    _ ≤ c.Q^2*(c.Q-c.o*t)*((c.Q-c.l)*(c.Q-c.o*t)^3) *
        ((c.Q-c.T*t)*(c.Q-c.C)) := by
      rw [show 4 = 3+1 by rfl, pow_succ' (c.Q-c.o)]
      have ht' : c.Q-c.g*t ≤ c.Q := sub_le_self _ (mul_nonneg hy.le ht₀)
      have hh' : c.Q-c.o ≤ c.Q-c.o*t := sub_le_sub_left hm _
      dsimp only [c] at *
      gcongr
    _ = _ := by
      dsimp only [c]
      rw [show 4 = 3+1 by rfl,pow_succ (M.chart.Q-M.chart.o*t) 3]
      simp only [mul_assoc,mul_comm,mul_left_comm]

/-- Right comparison with all remaining coefficients positive. -/
theorem right_raw (ht : t ∈ Ico (0 : ℝ) 1) :
    let c := M.chart
    (c.Q + c.P * t) * (c.Q - c.Q * t) * (c.Q + c.A) * (c.Q - c.R) *
      ((c.Q - c.J * c.Q * t) * (c.Q - c.J * c.Q)) <
    (c.Q - c.F * t) ^ 2 * (c.Q - c.H * t) ^ 2 * c.Q ^ 2 := by
  let c := M.chart
  have hy := c.oq
  have hj : c.J*c.Q < c.Q := mul_lt_of_lt_one_left c.qp M.J_one
  have hh : c.J*c.Q*t < c.Q := (mul_lt_of_lt_one_right (mul_pos c.J_pos c.qp) ht.2).trans hj
  have hd := mul_pos (mul_pos (mul_pos
    (sub_pos.mpr ((mul_lt_of_lt_one_right c.tp ht.2).trans c.tq))
    (sub_pos.mpr (c.lo.trans_lt (c.one.trans hy)))) (sub_pos.mpr c.cq))
    (pow_pos (sub_pos.mpr ((mul_lt_of_lt_one_right c.op ht.2).trans (c.one.trans hy))) 4)
  have he := M.exact_right ht
  refine transport hd (mul_pos (sub_pos.mpr hh) (sub_pos.mpr hj))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_ (M.right_loss ht)
  dsimp only [third,fourth,L₀] at he
  simp only [mul_neg, mul_one,sub_neg_eq_add,← sub_eq_add_neg] at he
  convert he using 1 <;> dsimp only [c] <;> simp only [mul_assoc,mul_comm,mul_left_comm]

end
end SPR.N8.Infinity.Model
