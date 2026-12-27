import SPR.N9.Minor.Plot
import SPR.N9.Ratio.Peel

/-!
# Dividing out all three squares keeps a positive value at zero
-/

namespace SPR.N9.Minor

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)

open SPR.General.RadiusBound

theorem origin : 0 < L.S.eval 0 := by
  simp only [S,Data.Q,eval_add,eval_mul,eval_X,zero_mul,add_zero]
  exact mul_pos (L.ok.start false) (L.ok.initial false false)

theorem peel : ∃ p : ℝ[X], p.natDegree ≤ 3 ∧ 0 < p.eval 0 ∧
    ∀ t, L.S.eval t = L.tail t * p.eval t := by
  obtain ⟨p,h⟩ := (L.ok.sheet false false).peel L.gp L.gw L.wq
    (L.c₁.zero false false (by decide) (by decide)) (L.c₂.zero false false (by decide) (by decide))
    (L.last.zero false false (by decide) (by decide))
  refine ⟨p,h.sheet.degree,h.pos L.origin,fun t ↦ ?_⟩
  rw [S,h.factor,eval_mul,eval_pow,eval_nodeProduct,Fin.prod_univ_three]
  change ((t - L.g) * (t - L.w) * (t - L.q)) ^ 2 * p.eval t = _
  rw [tail,← neg_sub L.g,← neg_sub L.w,← neg_sub L.q]
  rw [neg_mul_neg,mul_neg,neg_sq]

theorem extract : ∃ a c k h : ℝ, 0 < h ∧ ∀ t : ℝ, 0 < L.b + t →
    L.amp * L.S.eval (L.b + t) = (L.b + t) * L.tail (L.b + t) *
      (Site.quadratic a c k t + Site.rem L.b h t) := by
  obtain ⟨p,hd,hp,he⟩ := L.peel
  refine ⟨L.amp * (p.coeff 1 + L.b * p.coeff 2 + L.b ^ 2 * p.coeff 3),
    L.amp * (p.coeff 2 + 2 * L.b * p.coeff 3),L.amp * p.coeff 3,
    L.amp * p.eval 0,mul_pos L.amp_pos hp,fun t ht ↦ ?_⟩
  rw [he,eval_eq_sum_range' (show p.natDegree < 4 by omega),← coeff_zero_eq_eval_zero]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    Site.quadratic,Site.rem]
  field_simp
  ring
end Frame

end
end SPR.N9.Minor

