import SPR.N9.Quartet.Big

/-!
# The true second slope is affordable for all large initial nodes
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


theorem crude (hm : 2 ≤ M.m) :
    M.A < M.r * (5 + 2 * M.q + 2 * (2 + 3 * M.q) * M.T) := by
  have hh := M.strict
  have hm₀ := M.mp
  have hp := M.pp
  have hy : 5 * M.z - 1 - 2 * M.b ≤ 3 := by
    unfold z b
    field_simp
    linarith only [M.low,M.step,hm₀]
  have hc : 1 + 2 * M.q - M.k * (1 + M.q) / M.m ≤ 2 + 3 * M.q := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right M.low (add_pos zero_lt_one M.qp).le,
      mul_le_mul_of_nonneg_right hm (add_pos zero_lt_one M.qp).le]
  have hd : 5 * M.z - 1 - 2 * M.b - M.z / M.A ≤ 3 := by
    linarith only [hy,div_pos M.zp M.Ap]
  have ht : M.A < Scalar.value M.m M.p M.k M.q M.a M.T M.r :=
    (lt_mul_of_one_lt_right M.Ap (lt_add_of_pos_right _ M.jp)).trans hh
  change M.A < 2 * (1 + M.q) * M.r + (5 * M.z - 1 - 2 * M.b - M.z / M.A) * M.r ^ 2 +
    2 * (1 + 2 * M.q - M.k * (1 + M.q) / M.m) * M.r * M.T at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hd (sq_nonneg M.r),
    mul_lt_mul_of_pos_left M.limit M.rp,mul_le_mul_of_nonneg_right hc (mul_pos M.rp M.tp).le]

theorem share_big (hm : 2 ≤ M.m) (hq : 4 * M.g + 7 < M.q) :
    1 < M.r * (2 + 4 * M.T) := by
  have he : 5 + 2 * M.q < 2 * M.A := by unfold A; linarith only [hq,M.gp,M.eq]
  have hf : 2 * (2 + 3 * M.q) < 4 * M.A := by unfold A; linarith only [hq,M.gp,M.eq]
  have hh : 5 + 2 * M.q + 2 * (2 + 3 * M.q) * M.T < (2 + 4 * M.T) * M.A := by
    linarith only [he,mul_lt_mul_of_pos_right hf M.tp]
  apply lt_of_mul_lt_mul_right _ M.Ap.le
  linarith only [M.crude hm,mul_lt_mul_of_pos_left hh M.rp]

theorem funded_big (hm : 2 ≤ M.m) : 0 ≤ M.z - M.g + 2 * M.T + M.a * M.J / 2 := by
  have hx : -M.X = M.z - M.g := by unfold X; ring
  rw [←hx]
  rcases le_or_gt M.X (2 * M.T) with h|h
  · linarith only [h,mul_pos M.ap M.jp]
  have hq := M.raise hm h
  have hh : 2 * (M.X - 2 * M.T) * (2 + 4 * M.T) < M.a * M.H := by
    linarith only [M.charge hq,sq_nonneg (M.X - 4 * M.T),M.tp]
  rw [←M.actual]
  linarith only [mul_lt_mul_of_pos_right hh M.rp,
    mul_lt_mul_of_pos_left (M.share_big hm hq) (sub_pos.mpr h)]

end Model
end
end SPR.N9.Quartet

