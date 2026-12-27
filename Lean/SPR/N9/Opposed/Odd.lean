import SPR.N9.Opposed.Stronger

/-!
# Compare the true lower odd axis at three marked positions
-/

namespace SPR.N9.Opposed

noncomputable section


open Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)


theorem negative : 0 < -L.H.eval L.v :=
  neg_pos.mpr (L.ok.second true false (L.ηu.trans L.uv) L.vB)

theorem first_odd : L.D₁.eval L.u < -L.H.eval L.u := by
  have h := L.ok.second true true L.ξu (L.ui.trans L.iβ)
  rw [D₁,Normal.Data.W,eval_sub,H]
  linarith only [h]

theorem middle_odd : -L.H.eval L.v < L.D₁.eval L.v := by
  have h := L.ok.third true true L.βv L.vN
  rw [D₁,Normal.Data.W,eval_sub,H]
  linarith only [h]

theorem late_odd : L.D₁.eval L.p < -L.H.eval L.p := by
  have hp := L.δp
  have h₀ := L.ξu.trans (L.uv.trans L.vp)
  have h₁ := L.βv.trans L.vp
  have h₂ := L.Nδ.trans hp
  have h₃ : L.p < L.O := L.late₂.before true true 3 (by decide) (by decide)
  have h : L.H₁.eval L.p < 0 := by
    rw [L.ok.edge_eval true true]
    exact mul_neg_of_pos_of_neg (L.ok.top _ _) (mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (sub_pos.mpr h₀) (sub_pos.mpr h₁)) (sub_pos.mpr h₂))
      (sub_neg.mpr h₃))
  rw [D₁,Normal.Data.W,eval_sub]
  change L.H₁.eval L.p - L.H.eval L.p < _
  linarith only [h]

theorem fee_left :
    L.D₁.eval L.u < L.D₁.eval L.v *
      ((1-L.left L.η)*(1+L.right L.x)*(1+L.right L.y)*(1+L.right L.o)) := by
  have h₀ := sub_pos.mpr (L.lone L.ηu)
  have h₁ := L.rplus L.vB
  have h₂ := L.rplus L.vV
  have h₃ := L.rplus L.vo
  have he : -L.H.eval L.u = -L.H.eval L.v *
      ((1-L.left L.η)*(1+L.right L.B)*(1+L.right L.V)*(1+L.right L.o)) := by
    rw [L.ok.edge_eval true false,L.ok.edge_eval true false]
    rw [L.lread L.ηu,L.rread L.vB,L.rread L.vV,L.rread L.vo]
    ring
  refine L.first_odd.trans (he.trans_lt ?_)
  refine (mul_lt_mul_of_pos_right L.middle_odd (by positivity : 0 <
    (1-L.left L.η)*(1+L.right L.B)*(1+L.right L.V)*(1+L.right L.o))).trans ?_
  apply mul_lt_mul_of_pos_left _ (L.ok.pos true _ L.vpos)
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul (mul_lt_mul_of_pos_left (add_lt_add_right (L.rmono L.vx L.xB) _) h₀)
      (add_le_add_right (L.rmono L.vy L.yV).le _) (by positivity)
      (mul_pos h₀ (add_pos one_pos (L.rplus L.vx))).le) (by positivity)

end Layout

end
end SPR.N9.Opposed

