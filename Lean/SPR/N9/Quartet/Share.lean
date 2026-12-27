import SPR.N9.Quartet.Affordable

/-!
# The actual positive coefficient makes a small share expensive
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


theorem ratio_test :
    M.A < M.r * (2 * (1 + M.q) + 5 * M.z + 2 * (2 + 3 * M.q) * M.T) := by
  have hh := M.strict
  have hm := M.mp
  have hq := M.qp
  have hc : 1 + 2 * M.q - M.k * (1 + M.q) / M.m < 2 + 3 * M.q := by
    field_simp
    linarith only [mul_pos M.positive (add_pos zero_lt_one hq)]
  have hd : 5 * M.z - 1 - 2 * M.b - M.z / M.A < 5 * M.z := by
    linarith only [M.bp,div_pos M.zp M.Ap]
  have ht : M.A < Scalar.value M.m M.p M.k M.q M.a M.T M.r :=
    (lt_mul_of_one_lt_right M.Ap (lt_add_of_pos_right _ M.jp)).trans hh
  change M.A < 2 * (1 + M.q) * M.r + (5 * M.z - 1 - 2 * M.b - M.z / M.A) * M.r ^ 2 +
    2 * (1 + 2 * M.q - M.k * (1 + M.q) / M.m) * M.r * M.T at ht
  linarith only [ht,mul_lt_mul_of_pos_right hd (sq_pos_of_pos M.rp),
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left M.limit M.rp) M.zp,
    mul_lt_mul_of_pos_right hc (mul_pos M.rp M.tp)]

theorem share_test (ht : M.T < M.X) : 1 < M.r * (2 + 6 * M.G) := by
  have ha : 1 + M.q < M.A := by unfold A; linarith only [M.qa]
  have he : 2 * (2 + 3 * M.q) < 6 * M.A := by linarith only [ha]
  have hu : 1 < M.A := lt_add_of_pos_right _ M.ap
  have hg : M.g < M.G := by
    unfold G
    rw [M.step]
    linarith only [mul_pos M.mp M.gp]
  have hx : 5 * M.z + 6 * M.T < 6 * M.G := by unfold X at ht; linarith only [M.zp,ht,hg]
  have hh : 2 * (1 + M.q) + 5 * M.z + 2 * (2 + 3 * M.q) * M.T < (2 + 6 * M.G) * M.A := by
    linarith only [ha,mul_lt_mul_of_pos_right he M.tp,mul_lt_mul_of_pos_right hx M.Ap,
      mul_lt_mul_of_pos_left hu M.zp]
  apply lt_of_mul_lt_mul_right _ M.Ap.le
  linarith only [M.ratio_test,mul_lt_mul_of_pos_left hh M.rp]

end Model
end
end SPR.N9.Quartet

