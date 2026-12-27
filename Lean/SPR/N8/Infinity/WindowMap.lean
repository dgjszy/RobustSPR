import SPR.N8.Infinity.Circle

/-!
# Reading both windows at the same physical parameters

The left parameter is (P,λ), the right parameter is (Q,-μ).
The unit endpoint gives p or q. A zero parameter gives v and is
included on both sides.
-/

namespace SPR.N8.Infinity.Layout

open Set

noncomputable section

variable (L : Layout) {x y u : ℝ}

theorem p_distance (he : x + y ≠ 0) :
    L.atXY x y - L.p = (L.v - L.p) * (x - L.chart.P * y) / (x + y) := by
  rw [L.linear x y he L.pv.ne,show L.chart.P = -L.χ L.p from rfl,neg_mul,sub_neg_eq_add]

theorem q_distance (he : x + y ≠ 0) :
    L.atXY x y - L.q = (L.v - L.q) * (x + L.chart.Q * y) / (x + y) :=
  L.linear x y he L.vq.ne'

theorem p_read : L.atXY L.chart.P 1 = L.p := by
  apply sub_eq_zero.mp
  rw [L.p_distance (add_pos L.chart.pp zero_lt_one).ne',mul_one,sub_self,mul_zero,zero_div]

theorem q_read : L.atXY L.chart.Q (-1) = L.q := by
  apply sub_eq_zero.mp
  rw [L.q_distance (show L.chart.Q + -1 ≠ 0 by linarith only [L.chart.oq]),
    mul_neg_one,add_neg_cancel,mul_zero,zero_div]

theorem inside (he : 0 < x + y) (hl : 0 < x - L.chart.P * y) (hr : 0 < x + L.chart.Q * y) :
    L.atXY x y ∈ Ioo L.p L.q := by
  constructor
  · apply sub_pos.mp
    rw [L.p_distance he.ne']
    exact div_pos (mul_pos (sub_pos.mpr L.pv) hl) he
  · apply sub_neg.mp
    rw [L.q_distance he.ne']
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr L.vq) hr) he

theorem inside_left (hu : u ∈ Ico (0 : ℝ) 1) :
    L.atXY L.chart.P u ∈ Ioo L.p L.q :=
  L.inside (add_pos_of_pos_of_nonneg L.chart.pp hu.1)
    (sub_pos.mpr (mul_lt_of_lt_one_right L.chart.pp hu.2))
    (add_pos_of_pos_of_nonneg L.chart.pp (mul_nonneg L.chart.qp.le hu.1))

theorem inside_right (hu : u ∈ Ico (0 : ℝ) 1) :
    L.atXY L.chart.Q (-u) ∈ Ioo L.p L.q := by
  apply L.inside
  · rw [← sub_eq_add_neg]
    exact sub_pos.mpr (hu.2.trans L.chart.oq)
  · rw [mul_neg,sub_neg_eq_add]
    exact add_pos_of_pos_of_nonneg L.chart.qp (mul_nonneg L.chart.pp.le hu.1)
  · rw [mul_neg,← sub_eq_add_neg]
    exact sub_pos.mpr (mul_lt_of_lt_one_right L.chart.qp hu.2)

/-- Fourth powers use the genuine ratio of positive physical frequencies. -/
theorem scaled_fourth (he : x + y ≠ 0) :
    (x + y) ^ 4 * (L.atXY x y) ^ 4 = L.v ^ 4 * (x + L.chart.o * y) ^ 4 := by
  rw [← mul_pow,atXY,mul_div_cancel₀ _ he,← mul_pow,
    show L.chart.o = L.i/L.v from rfl,mul_add,← mul_assoc L.v,mul_div_cancel₀ _ L.v_pos.ne']

end
end SPR.N8.Infinity.Layout
