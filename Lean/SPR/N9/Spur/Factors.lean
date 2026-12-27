import SPR.N9.Spur.Axes

/-!
# Keeping the leading factor and both terminal comparisons
-/

namespace SPR.N9.Spur

noncomputable section


open Polynomial Bands Origin SPR.N8
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair)

namespace Source

variable {b : Bool} (B : Source b)

theorem nonneg (u v : Bool) {t : ℝ} (ht : -B.ε ≤ t) :
    0 ≤ (taylor B.ε (B.D.Q u v)).eval t := by
  rw [taylor_eval]
  exact (B.valid.sheet u v).nonneg _ (by linarith only [ht])

theorem degree (u v : Bool) : (taylor B.ε (B.D.Q u v)).natDegree ≤ 8 :=
  (natDegree_taylor _ _).trans_le (B.valid.sheet u v).degree

theorem top (u : Bool) : (taylor B.ε (B.D.Q u false)).coeff 8 =
    B.ν * (B.D.A true false).coeff 4 := by
  rw [moved_top (B.valid.sheet _ _).degree,B.valid.lead_eq]

theorem pos : 0 < B.S.coeff 8 := by
  rw [S,B.top]
  exact mul_pos B.valid.lead (B.valid.top _ _)

theorem add_odd (t : ℝ) :
    B.S.eval t + B.μ * core B.layout t * B.W.eval t = B.Q.eval t := by
  simp only [S,Q,W,taylor_eval,Shift.Data.Q,Shift.Data.W,eval_add,eval_mul,eval_sub]
  rw [B.lo_mul]
  ring

theorem add_even (a : Bool) (t : ℝ) :
    (taylor B.ε (B.D.Q a false)).eval t + B.ν * B.layout.X t * B.E.eval t =
      (taylor B.ε (B.D.Q a true)).eval t := by
  rw [← B.hi_mul]
  simp only [E,taylor_eval,Shift.Data.Q,Shift.Data.W,eval_add,eval_mul,eval_sub]
  ring

theorem base (t : ℝ) :
    B.S.eval t = B.ν * B.layout.X t * (B.D.A true false).eval (t + B.ε) +
      B.μ * B.layout.T t * B.H.eval t := by
  rw [S,taylor_eval,Shift.Data.Q,eval_add,eval_mul,eval_mul,B.hi_mul,B.lo_mul]
  unfold core Layout.T
  linear_combination -B.μ*((B.layout.c-t)*(B.layout.d-t)*(B.layout.j-t))*B.lower t

theorem s_ray : Early.Ray B.S := by
  refine ⟨?_,fun t ht ↦ B.nonneg true false ((neg_neg_of_pos B.ep).le.trans ht)⟩
  rw [B.base,show B.layout.T 0 = 0 by simp [Layout.T],mul_zero,zero_mul,add_zero,zero_add]
  have hx : 0 < B.layout.X 0 := by
    simp only [Layout.X,sub_zero]
    exact mul_pos (mul_pos (mul_pos B.layout.rpos B.layout.spos) B.layout.hpos) B.layout.lpos
  exact mul_pos (mul_pos B.valid.lead hx)
    (B.valid.first true false (B.valid.bands false true true false 0 0 (by decide)))

theorem q_ray : Early.Ray B.Q := by
  refine ⟨?_,fun t ht ↦ B.nonneg false false ((neg_neg_of_pos B.ep).le.trans ht)⟩
  rw [← B.add_odd,core,sub_zero,sub_zero,sub_zero]
  exact add_pos B.s_ray.zero (mul_pos (mul_pos B.lo_pos
    (mul_pos (mul_pos B.layout.cpos B.layout.dpos) B.layout.pj)) B.d0)

theorem lower_form : ∃ L : Pair, ∀ t, B.S.eval t = B.S.coeff 8 * B.layout.S L t :=
  Five.factorS B.layout B.s_ray (B.degree _ _) B.pos
    ((moved _ _ B.τ).trans (B.start.zero _ _ (by decide) (by decide)))
    ((moved _ _ B.x).trans (B.late.zero _ _ (by decide) (by decide)))
    ((moved _ _ B.y).trans (B.last.zero _ _ (by decide) (by decide)))

theorem upper_form : ∃ Q, Form 4 1 Q ∧
    ∀ t, B.Q.eval t = B.S.coeff 8 * (B.layout.U t ^ 2 * Q t) := by
  have he : B.S.coeff 8 = B.Q.coeff 8 := (B.top true).trans (B.top false).symm
  rw [he]
  exact Five.factorQ B.layout B.q_ray (B.degree _ _) (he ▸ B.pos)
    ((moved _ _ B.u).trans (B.mid.zero _ _ (by decide) (by decide)))
    ((moved _ _ B.v).trans (B.mid₂.zero _ _ (by decide) (by decide)))

end Source

end
end SPR.N9.Spur

