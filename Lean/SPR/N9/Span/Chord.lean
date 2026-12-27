import SPR.N9.Span.Descent

/-!
# A terminal derivative gives the whole chord through c and d
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h


open SPR.N8.Twin

theorem right (S : Prism.Split p) :
    (L.y-L.d)^2 * S.B.val L.c < (L.y-L.c)^2 * S.B.val L.d := by
  have hp := h.pos L.y_pos
  have hb := (S.above L.last.pos hp).2
  have hh := h.end_rate
  rw [rate S L.last.pos hp] at hh
  have he : 0 ≤ 2*(L.y-S.A.m)/S.A.val L.y :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr
      ((h.starts_left S).trans (L.ac.trans L.cy)).le)) (S.A.nn L.last.pos.le)
  have hs := lt_of_le_of_lt (le_add_of_nonneg_left he) hh
  have h₀ := sub_pos.mpr L.cy
  have h₁ := sub_pos.mpr L.dy
  field_simp at hs
  unfold Pair.val quad at hs ⊢
  linarith only [mul_lt_mul_of_pos_left hs (sub_pos.mpr L.cd)]

theorem increase :
    (L.y-L.d)^2 * p.eval L.c < (L.y-L.c)^2 * p.eval L.d := by
  obtain ⟨S⟩ := h.factor_pair
  have hs : S.A.val L.c ≤ S.A.val L.d := by
    rw [← sub_nonneg,S.A.delta]
    exact mul_nonneg (sub_nonneg.mpr L.cd.le)
      (by linarith only [h.starts_left S,L.ac,L.cd])
  have ht := pos_of_mul_pos_left
    ((S.equation L.d).symm ▸ h.pos (L.pos_d false) :
      0 < p.coeff 4*S.A.val L.d*S.B.val L.d) (S.B.nn L.dp.le)
  rw [S.equation,S.equation]
  apply lt_of_le_of_lt _ (show (L.y-L.d)^2 * (p.coeff 4*S.A.val L.d*S.B.val L.c) <
      (L.y-L.c)^2 * (p.coeff 4*S.A.val L.d*S.B.val L.d) from by
    linarith only [mul_lt_mul_of_pos_left (h.right S) ht])
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs S.qp.le) (S.B.nn L.cp.le)) (sq_nonneg _)

end Residual

end
end SPR.N9.Span.Layout

