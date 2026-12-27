import SPR.N9.Quartet.Small
import SPR.N9.Quartet.NearSquare

/-!
# The tiny leading position and the global contradiction
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


theorem tiny_square (hm : M.m < 2 / 7) (hg : M.m ≤ M.G) :
    M.line ^ 2 ≤ 8 * M.total := by
  have hx : 0 ≤ M.X := by
    unfold X z
    rw [sub_nonneg,div_le_iff₀ M.pp,mul_comm M.g]
    exact hg
  have hh : M.line ≤ M.X + 6 * M.z := by
    unfold line X
    linarith only [div_pos M.zp M.Ap]
  have hq := pow_le_pow_left₀ M.line_pos.le hh 2
  have hz := M.tiny_z hm
  have h₁ := mul_lt_mul_of_pos_right hz M.zp
  have h₂ := mul_le_mul_of_nonneg_right hz.le hx
  by_cases hc : M.T < M.X ∨ 1 < M.X
  · have hs : 3 * M.X ≤ 2 * M.a * M.H := by
      rcases hc with h|h
      · linarith only [M.twice h,hx]
      exact (M.tiny_H hm h).le
    have ha : 1 + M.X < M.A := by
      unfold A X
      linarith only [M.zp,M.gq,M.qa]
    unfold total
    linarith only [hq,h₁,h₂,hx,sq_nonneg M.X,mul_le_mul_of_nonneg_left hs M.Ap.le,
      mul_le_mul_of_nonneg_right ha.le hx,mul_pos M.tp M.Dp]
  push Not at hc
  have he := mul_le_mul_of_nonneg_right (M.tiny_base hm) hx
  unfold total
  linarith only [hq,h₁,h₂,hx,he,mul_le_mul_of_nonneg_right hc.2 hx,
    mul_le_mul_of_nonneg_right hc.1 M.Dp.le,mul_pos (mul_pos M.Ap M.ap) M.hp]

include M in
theorem impossible : False := by
  apply M.contradiction_of_square
  rcases le_or_gt 2 M.m with hm|hm
  · exact M.far_square hm
  rcases lt_or_ge M.G M.m with h|h
  · exact M.near_square hm (Or.inl h)
  rcases le_or_gt (2 / 7) M.m with he|he
  · exact M.near_square hm (Or.inr he)
  exact M.tiny_square he h

end Model
end
end SPR.N9.Quartet

