import SPR.N9.Quartet.Expansion

/-!
# Two direct bounds near zero replace a degenerate polynomial chart
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


theorem tiny_z (h : M.m < 2 / 7) : M.z < 2 / 9 := by
  rw [z,div_lt_iff₀ M.pp]
  linarith only [h,M.step]

theorem tiny_base (h : M.m < 2 / 7) : M.A + 5 / 9 ≤ 2 * M.D := by
  have hp := M.pp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left M.base zero_le_two)
  unfold L₀ A
  rw [M.eq]
  field_simp
  rw [M.step]
  linarith only [h,mul_lt_mul_of_pos_right h M.qp,mul_lt_mul_of_pos_left M.gq M.mp,M.gq]

theorem tiny_H (h : M.m < 2 / 7) (hx : 1 < M.X) : 3 * M.X < 2 * M.a * M.H := by
  have ht : 1 < M.g := by unfold X at hx; linarith only [hx,M.zp]
  have hq := ht.trans M.gq
  have hp : 7 * M.m < M.p ^ 3 := by
    rw [M.step]
    linarith only [mul_pos (show 0 < 1 - M.m by linarith only [h])
      (show 0 < 1 - 3 * M.m by linarith only [h]),pow_pos M.mp 3]
  have hu : 8 + 17 * M.p * M.q < 32 * M.q := by
    rw [M.step]
    linarith only [hq,M.qp,mul_lt_mul_of_pos_right h M.qp]
  have hv : 3 * M.g < 2 * M.H := by
    apply lt_of_mul_lt_mul_right _ (mul_pos M.mp M.qp).le
    linarith only [M.raised (by linarith only [h]),
      mul_lt_mul_of_pos_left hu (mul_pos M.hp M.mp),
      mul_lt_mul_of_pos_right hp (mul_pos M.qp M.gp),mul_pos (mul_pos M.mp M.qp) M.gp]
  unfold X
  linarith only [hv,M.zp,mul_lt_mul_of_pos_right (hq.trans M.qa) M.hp]

end Model
end
end SPR.N9.Quartet

