import SPR.N9.Relay.Positions

/-!
# Paying all four coordinate changes with one common bound
-/

namespace SPR.N9.Relay

noncomputable section

namespace Positions

variable (T : Positions)


private theorem share : (1 - T.u) ^ 2 ≤ (1 - T.a) * (1 - T.j) := by
  rw [sq]
  exact mul_le_mul (sub_le_sub_left T.au.le _) (sub_le_sub_left T.ju.le _) T.u0.le T.a0.le

private theorem small {x : ℝ} (h : 0 < x) (k : x < 1) : (1 - x) ^ 2 ≤ 1 := by
  simpa using pow_le_pow_left₀ (sub_pos.mpr k).le (sub_le_self (1:ℝ) h.le) 2

theorem one : (1 - T.a) * ((1 - T.b) * (1 - T.w) * (1 - T.y)) ^ 2 ≤ T.H := by
  have hw := T.ju.trans (T.uv.trans T.vw)
  have h := mul_le_mul (small T.pos_b T.b1) (sub_le_sub_left hw.le 1)
    T.w0.le zero_le_one
  have ht := mul_le_mul_of_nonneg_right h
    (mul_nonneg (mul_pos T.a0 T.w0).le (sq_nonneg (1 - T.y)))
  unfold H
  convert ht using 1 <;> ring

theorem two : (1 - T.b) * ((1 - T.u) * (1 - T.w) * (1 - T.y)) ^ 2 ≤ T.H := by
  have hh : (1 - T.b) * (1 - T.w) ≤ 1 := mul_le_one₀ (sub_le_self _ T.pos_b.le)
    T.w0.le (sub_le_self _ T.pos_w.le)
  have h := mul_le_mul T.share hh (mul_pos T.b0 T.w0).le (mul_pos T.a0 T.j0).le
  have ht := mul_le_mul_of_nonneg_right h (mul_nonneg T.w0.le (sq_nonneg (1 - T.y)))
  unfold H
  convert ht using 1 <;> ring

theorem three : (1 - T.w) * ((1 - T.u) * (1 - T.v) * (1 - T.y)) ^ 2 ≤ T.H := by
  have h := mul_le_mul T.share (small T.pos_v T.v1) (sq_nonneg _) (mul_pos T.a0 T.j0).le
  have ht := mul_le_mul_of_nonneg_right h (mul_nonneg T.w0.le (sq_nonneg (1 - T.y)))
  unfold H
  convert ht using 1 <;> ring

theorem four : (1 - T.y) * ((1 - T.u) * (1 - T.v) * (1 - T.p)) ^ 2 ≤ T.H := by
  have hp : (1 - T.p) ^ 2 ≤ (1 - T.w) * (1 - T.y) := by
    rw [sq]
    exact mul_le_mul (sub_le_sub_left T.wp.le _) (sub_le_sub_left T.yp.le _) T.p0.le T.w0.le
  have h := mul_le_mul T.share (small T.pos_v T.v1) (sq_nonneg _) (mul_pos T.a0 T.j0).le
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul h hp (sq_nonneg _)
    (mul_nonneg (mul_pos T.a0 T.j0).le zero_le_one)) T.y0.le
  unfold H
  convert ht using 1 <;> ring

end Positions

end
end SPR.N9.Relay

