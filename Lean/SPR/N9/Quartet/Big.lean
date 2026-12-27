import SPR.N9.Quartet.Model

/-!
# A large initial node makes the second gain estimate unnecessary
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


theorem reserve (hm : 2 ≤ M.m) (ht : M.T < M.X) : 4 * M.g + 3 < M.q := by
  have he := mul_le_mul_of_nonneg_right
    (show 4 ≤ M.m ^ 2 by nlinarith only [hm]) (mul_pos M.gp (add_pos zero_lt_one M.tp)).le
  apply lt_of_mul_lt_mul_right _ M.tp.le
  unfold X at ht
  linarith only [M.growth,he,ht,M.zp]

theorem raise (hm : 2 ≤ M.m) (ht : 2 * M.T < M.X) : 4 * M.g + 7 < M.q := by
  have he := mul_le_mul_of_nonneg_right
    (show 4 ≤ M.m ^ 2 by nlinarith only [hm]) (mul_pos M.gp (add_pos zero_lt_one M.tp)).le
  apply lt_of_mul_lt_mul_right _ M.tp.le
  unfold X at ht
  linarith only [M.growth,he,ht,M.zp]

theorem enough (hq : 4 * M.g + 3 < M.q) : M.g < 3 * M.H := by
  apply lt_of_mul_lt_mul_right _ M.qp.le
  linarith only [M.cheap,mul_lt_mul_of_pos_right hq M.hp,mul_pos M.gp M.hp,M.hp]

theorem extra (hm : 2 ≤ M.m) (ht : M.T < M.X) : 2 * M.X < M.a * M.H := by
  have hq := M.reserve hm ht
  have he := M.enough hq
  unfold X
  linarith only [mul_lt_mul_of_pos_right hq M.hp,mul_pos M.gp M.hp,
    congrArg (fun x => x * M.H) M.eq,he,M.zp]

theorem charge (hq : 4 * M.g + 7 < M.q) :
    4 * M.X + M.X ^ 2 < M.a * M.H := by
  have he := M.enough (by linarith only [hq])
  have ht : 7 * M.g + 14 < M.a := by linarith only [M.eq,hq]
  have hh : 4 * M.g + M.g ^ 2 < M.a * M.H := by
    linarith only [he,mul_lt_mul_of_pos_left he M.ap,mul_lt_mul_of_pos_right ht M.gp,
      M.gp,sq_nonneg M.g]
  unfold X
  linarith only [hh,mul_pos M.zp M.gp,mul_lt_mul_of_pos_left M.zl M.zp,M.zp]

end Model
end
end SPR.N9.Quartet

