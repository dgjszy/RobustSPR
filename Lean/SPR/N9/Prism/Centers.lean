import SPR.N9.Prism.Quartic
import SPR.N9.Prism.Descent
import SPR.N8.Twin.Coefficients

/-!
# A genuine late pair, even allowing a positive fourth coefficient of the width
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio Prism

noncomputable section

variable (L : Layout 5)

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h


open SPR.N8.Twin

theorem factor_pair : Nonempty (Prism.Split p) := by
  obtain ⟨A,B,he⟩ := split h.sheet.degree h.quartic_pos ⟨h.pos L.whole,h.sheet.nonneg⟩
  rcases le_total A.m B.m with hr|hr
  · exact ⟨A,B,hr,h.quartic_pos,he⟩
  exact ⟨B,A,hr,h.quartic_pos,fun t ↦ (he t).trans (mul_right_comm _ _ _)⟩

variable (S : Prism.Split p)

theorem starts_left : S.A.m < L.a := by
  have ha : 0 < L.a := L.low.pos
  have hp := h.pos (L.one_pos L.low)
  obtain ⟨hg,hb⟩ := S.above ha hp
  by_contra! hh
  have h₁ := (pow_le_pow_left₀ ha.le hh 2).trans (S.A.bound (ha.le.trans hh))
  have h₂ : S.rate L.a ≤ 0 := by
    unfold Prism.Split.rate
    exact mul_nonpos_of_nonneg_of_nonpos S.qp.le
      (sub_nonpos.mpr ((one_le_div (sq_pos_of_pos ha)).mpr h₁))
  have he := h.start_rate
  rw [S.normalized ha hp] at he
  have h₃ := div_nonpos_of_nonpos_of_nonneg h₂ hg.le
  have h₄ : 2*(L.a-S.B.m)/S.B.val L.a ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [hh,S.order]) hb.le
  linarith only [he,h₃,h₄]

theorem ends_right : L.c < S.B.m := by
  by_contra! hh
  have he (M : Pair) (hm : M.m ≤ L.c) : M.val L.c ≤ M.val L.d := by
    rw [← sub_nonneg,M.delta]
    exact mul_nonneg (sub_nonneg.mpr L.cd.le) (by linarith only [hm,L.cd])
  have hg := h.descends
  rw [S.equation,S.equation] at hg
  exact hg.not_ge (mul_le_mul (mul_le_mul_of_nonneg_left
    (he S.A (S.order.trans hh)) S.qp.le) (he S.B hh) (S.B.nn L.cp.le)
    (mul_nonneg S.qp.le (S.A.nn L.dp.le)))

theorem far_end (hy : S.B.m < L.y) : 3 * L.c + (L.y - L.c) < L.j - L.c := by
  have he : ∀ t, L.Q.eval t = L.Q.coeff 8*S.A.val t*S.B.val t*(L.v-t)^2*(L.u-t)^2 := by
    intro t
    rw [h.terms.top,h.factor,eval_mul,eval_pow,eval_mul,eval_sub,eval_sub,
      eval_X,eval_C,eval_C,S.equation]
    ring
  have hh := coefficient S.A S.B L.u L.v he
  rw [h.terms.next,h.terms.top] at hh
  have ht : 0 < L.charge 4 * (L.c + L.d + L.j - 2 * (L.a + L.b + L.x + L.y)) := by
    linarith only [hh,h.seventh,L.charge_nn 3,mul_pos h.quartic_pos (sub_pos.mpr
      (add_lt_add (add_lt_add (h.starts_left S) hy) L.ordered_sum))]
  have hk := pos_of_mul_pos_right ht (L.charge_nn 4)
  have ha : 0 < L.a := L.low.pos
  linarith only [hk,ha,L.dy₅,L.ordered_sum,L.cu,L.uv]

end Residual

end
end SPR.N9.Short.Layout

