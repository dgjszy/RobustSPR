import SPR.N9.Across45.Stronger

/-!
# Compare the true lower odd axis at three marked positions
-/

namespace SPR.N9.Across45

noncomputable section

open Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)

theorem pO : L.p < L.O := L.late₂.before true true 3 (by decide) (by decide)
theorem po : L.p < L.o := L.pO.trans L.Oo
theorem vo : L.v < L.o := L.vp.trans L.po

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
      ((1-L.left L.η)*(1+L.right L.B)*(1+L.right L.V)*(1+L.right L.o)) := by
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
  exact mul_lt_mul_of_pos_right L.middle_odd (by positivity)

end Layout

end
end SPR.N9.Across45
