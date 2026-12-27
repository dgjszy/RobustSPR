import SPR.N9.Quartet.Share

/-!
# A shortfall in the gain bounds its scaled argument
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


theorem near (ht : M.T < M.X) : M.m < M.G := by
  have he : M.p * M.z = M.m := mul_div_cancel₀ _ M.pp.ne'
  unfold X at ht
  unfold G
  linarith only [he,mul_lt_mul_of_pos_left (show M.z < M.g by linarith only [M.tp,ht]) M.pp]

theorem bound_main (hm : M.m ≤ 2) (ht : M.T < M.X) (hh : M.a * M.H < 2 * M.X) :
    4 * M.p * M.l * M.G ^ 2 < M.m * (M.G - M.m) * (8 + 17 * M.G) := by
  have hq : M.G < M.Q := mul_lt_mul_of_pos_left M.gq M.pp
  have h₁ : 8 * M.p * M.Q * M.G < M.H * M.m * (8 + 17 * M.Q) := by
    unfold G Q
    linarith only [M.raised hm]
  have he : M.p * M.z = M.m := mul_div_cancel₀ _ M.pp.ne'
  have h₂ : M.l * M.H < 2 * (M.G - M.m) := by
    unfold X at hh
    unfold l G
    linarith only [he,mul_lt_mul_of_pos_left hh M.pp]
  have h₃ : 4 * M.p * M.l * M.Q * M.G < M.m * (M.G - M.m) * (8 + 17 * M.Q) := by
    have hp : 0 < M.m * (8 + 17 * M.Q) := by have := M.Qp; have := M.mp; positivity
    linarith only [mul_lt_mul_of_pos_right h₁ M.lp,mul_lt_mul_of_pos_right h₂ hp]
  apply lt_of_mul_lt_mul_left _ M.Qp.le
  linarith only [mul_lt_mul_of_pos_left h₃ M.Gp,
    mul_lt_mul_of_pos_left hq (mul_pos M.mp (sub_pos.mpr (M.near ht)))]

theorem size_bound (hm : M.m ≤ 2) (ht : M.T < M.X) (hh : M.a * M.H < 2 * M.X) :
    M.G < 5 / 4 := by
  have h := M.bound_main hm ht hh
  have hl : M.G < M.l := mul_lt_mul_of_pos_left (M.gq.trans M.qa) M.pp
  by_contra! h₀
  have h₁ : 20 * M.p * M.G ^ 2 < 117 * M.m * (M.G - M.m) := by
    apply lt_of_mul_lt_mul_left _ M.Gp.le
    linarith only [mul_le_mul_of_nonneg_left h₀ (mul_pos M.mp (sub_pos.mpr (M.near ht))).le,
      h,mul_lt_mul_of_pos_left hl (mul_pos M.pp (sq_pos_of_pos M.Gp))]
  have h₂ : 0 ≤ 20 * M.G ^ 2 - 92 * M.m * M.G + 117 * M.m ^ 2 := by
    linarith only [sq_nonneg (10 * M.G - 23 * M.m),sq_nonneg M.m]
  rw [M.step] at h₁
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₀ (mul_pos M.mp M.Gp).le]

end Model
end
end SPR.N9.Quartet

