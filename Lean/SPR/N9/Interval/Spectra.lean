import SPR.N9.Interval.Layout
import SPR.N8.Vertical.Split

/-!
# The square and its adjacent quartic at the translated poles
-/

namespace SPR.N9.Interval

noncomputable section


open Polynomial Bands Shift Origin SPR.N8
open SPR.N8.Twin (Pair)

namespace Source

variable (B : Source)

abbrev big := taylor B.ε B.S
abbrev small := taylor B.ε B.Q
abbrev width := taylor B.ε B.E

theorem ray (v : Bool) : Early.Ray (taylor B.ε (B.D.Q false v)) := by
  refine ⟨?_,fun t ht ↦ ?_⟩
  · rw [taylor_eval,zero_add,Data.Q,eval_add,eval_mul,eval_mul,B.valid.root,mul_zero,zero_add]
    apply mul_pos _ (B.valid.first true v (B.valid.bands false false true v 0 0 (by decide)))
    rw [B.valid.hi_eval]
    have h₄ := B.er.trans (B.valid.mono 2 4 (by decide) (by decide) (by decide))
    have h₆ := h₄.trans (B.valid.mono 4 6 (by decide) (by decide) (by decide))
    have h₈ := h₆.trans (B.valid.mono 6 8 (by decide) (by decide) (by decide))
    exact mul_pos B.valid.lead (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr B.er) (sub_neg.mpr h₄)) (sub_neg.mpr h₆))
      (sub_neg.mpr h₈))
  rw [taylor_eval]
  exact (B.valid.sheet false v).nonneg _ (add_nonneg ht B.ep.le)

theorem degree (v : Bool) : (taylor B.ε (B.D.Q false v)).natDegree ≤ 8 :=
  (natDegree_taylor _ _).trans_le (B.valid.sheet false v).degree

theorem top (v : Bool) : 0 < (taylor B.ε (B.D.Q false v)).coeff 8 := by
  rw [moved_top (B.valid.sheet false v).degree,B.valid.lead_eq]
  exact mul_pos B.valid.lead (B.valid.top _ _)

theorem square (t : ℝ) :
    B.big.eval t = B.big.coeff 8 * (Vertical.line B.layout t) ^ 2 := by
  have hz := (Horizontal.squares (B.ray true) (B.degree true) B.layout.ap B.layout.ab
    B.layout.bw B.layout.wy ((moved B.S B.ε B.a).trans (B.low.zero _ _ (by decide) (by decide)))
    ((moved B.S B.ε B.b).trans (B.high.zero _ _ (by decide) (by decide)))
    ((moved B.S B.ε B.w).trans (B.late.zero _ _ (by decide) (by decide)))
    ((moved B.S B.ε B.y).trans (B.last.zero _ _ (by decide) (by decide)))).1 t
  rw [big,S,hz,Vertical.line]
  ring

theorem split : ∃ L M : Pair, L.p ≤ M.p ∧ ∀ t, B.small.eval t =
    B.small.coeff 8 * L.val t * M.val t * (B.layout.v - t) ^ 2 * (B.layout.u - t) ^ 2 :=
  Vertical.split (B.ray false) (B.degree false) (B.top false) B.layout.up B.layout.uv
    ((moved B.Q B.ε B.u).trans (B.mid.zero _ _ (by decide) (by decide)))
    ((moved B.Q B.ε B.v).trans (B.mid₂.zero _ _ (by decide) (by decide)))

theorem good : Middle.Width B.width :=
  moved_width B.ep ⟨(natDegree_sub_le _ _).trans
    (max_le (B.valid.deg true true) (B.valid.deg true false)),B.valid.widths true,
    B.valid.pos true⟩

theorem shifted_P (t : ℝ) : B.P.eval (t + B.ε) =
    B.P.coeff 4 * Vertical.four B.layout t := by
  rw [P,B.valid.hi_eval]
  have he (z : ℝ) : t + B.ε - z = -(z - B.ε - t) := by ring
  simp only [he,mul_neg,neg_mul,neg_neg]
  rfl

theorem gap (t : ℝ) :
    B.big.eval t = B.small.eval t + B.P.coeff 4 * Vertical.four B.layout t * B.width.eval t := by
  rw [← B.shifted_P,big,small,width,taylor_eval,taylor_eval,taylor_eval]
  simp only [S,Q,P,E,Data.Q,Data.W,eval_add,eval_mul,eval_sub]
  ring

end Source
end
end SPR.N9.Interval

