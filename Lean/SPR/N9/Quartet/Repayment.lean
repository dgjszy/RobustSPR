import SPR.N9.Quartet.Correction

/-!
# The measured gain dominates twice the possible remaining loss
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


theorem less_half (hm : M.m ≤ 2) (ht : M.T < M.X) (hh : M.a * M.H < 2 * M.X) :
    2 * M.m * M.p * (1 + M.T) * (M.q - M.g) < M.r := by
  have hg := M.Gp
  have hy := M.Yp
  have hp := M.pp
  have hv : 0 < 2 + 6 * M.G := by positivity
  have hz : M.p * M.z = M.m := mul_div_cancel₀ _ hp.ne'
  have h : M.p * (1 + M.T) < 1 + M.G := by
    unfold X at ht
    unfold G
    linarith only [hz,M.step,mul_lt_mul_of_pos_left ht hp]
  apply lt_of_mul_lt_mul_right _ hv.le
  refine lt_trans ?_ (M.share_test ht)
  rw [show 2 * M.m * M.p * (1 + M.T) * (M.q - M.g) = 2 * M.m * (1 + M.T) * M.Y by unfold Y; ring]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [M.correction hm ht hh,mul_lt_mul_of_pos_right h
    (mul_pos (mul_pos M.mp hy) hv)]

theorem twice (ht : M.T < M.X) : 2 * M.X ≤ M.a * M.H := by
  rcases le_total 2 M.m with hm|hm
  · exact (M.extra hm ht).le
  by_contra! hh
  have hp := M.pp
  have hm₀ := M.mp
  have hq := M.qp
  have hv : 0 < M.p ^ 2 * M.q / M.m := by positivity
  have h : M.r < 2 * (M.J / (M.p ^ 2 * M.q / M.m)) := by
    linarith only [M.joint,M.less_half hm ht hh]
  rw [←mul_div_assoc,lt_div_iff₀ hv,←M.actual] at h
  have he : M.p ^ 2 * M.q / M.m < 2 * M.H := lt_of_mul_lt_mul_left
    (by linarith only [h]) M.rp.le
  have hx : 4 * M.X ≤ M.a * (M.p ^ 2 * M.q / M.m) := by
    have hs := mul_lt_mul_of_pos_right M.gq M.gp
    have ht₁ := mul_lt_mul_of_pos_right M.qa M.qp
    have hy : 4 * M.z * M.X ≤ M.a * M.q := by
      unfold X
      linarith only [hs,ht₁,mul_lt_mul_of_pos_left M.gq hq,sq_nonneg (M.g - 2 * M.z)]
    have hz : M.p * M.z = M.m := mul_div_cancel₀ _ hp.ne'
    rw [←mul_div_assoc,le_div_iff₀ hm₀]
    linarith only [mul_le_mul_of_nonneg_left hy hp.le,
      congrArg (fun z => z * M.X) hz,
      mul_pos (mul_pos M.ap hq) (mul_pos hp (show 0 < M.p - 1 by linarith only [M.step,hm₀]))]
  linarith only [hx,mul_lt_mul_of_pos_left he M.ap,hh]

end Model
end
end SPR.N9.Quartet

