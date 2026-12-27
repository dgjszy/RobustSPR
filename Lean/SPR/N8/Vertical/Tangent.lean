import SPR.N8.Vertical.Early
import SPR.N8.Fourth.Contact
import SPR.N8.Twin.Rates

/-!
# The derivative identity at the last contact

Use the true quartic width in the reversed reading. The common
amplitudes cancel only after taking relative derivatives.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Twin

namespace Sheets

variable {S Q : ℝ[X]} (P : Sheets S Q)

open Fourth Filter Topology

theorem qy : 0 < Q.eval P.y := by
  have he := P.gap P.y
  rw [P.first,show line P.toLayout P.y = 0 by simp [line],zero_pow (by decide : 2 ≠ 0),
    mul_zero] at he
  have ht : four P.toLayout P.y < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (sub_neg.mpr (P.rc.trans P.cy)) (sub_neg.mpr P.cy)) (sub_neg.mpr P.dy))
    (sub_pos.mpr P.yj)
  linarith only [he,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg P.pp ht) (P.ew.pos _ P.yp)]

theorem slope_cap : Middle.slope P.E P.y ≤ 4 / P.y := by
  rw [Middle.slope,div_le_div_iff₀ (P.ew.pos _ P.yp) P.yp]
  have hd := P.ew.degree
  have hd' := P.E.natDegree_derivative_le
  rw [eval_eq_sum_range' (show P.E.derivative.natDegree < 4 by omega),
    eval_eq_sum_range' (show P.E.natDegree < 5 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  have hb := P.yp
  have hp := P.ew.coeff
  linarith only [hp 0,mul_nonneg (hp 1) hb.le,mul_nonneg (hp 2) (sq_nonneg P.y),
    mul_nonneg (hp 3) (pow_nonneg hb.le 3)]

theorem pair_rate {B : Pair} {t : ℝ} (h : 0 < B.val t) : Rate t B.val (B.rate t) := by
  unfold Rate Pair.rate
  rw [mul_div_cancel₀ _ h.ne']
  exact B.deriv t

theorem tangent :
    P.L.rate P.y + P.M.rate P.y + 2 / (P.y - P.v) + 2 / (P.y - P.u) =
    1 / (P.y - P.r) + 1 / (P.y - P.c) + 1 / (P.y - P.d) + 1 / (P.y - P.j) +
      Middle.slope P.E P.y := by
  obtain ⟨h₁,h₂⟩ := P.both P.yp P.qy
  have hv := P.vw.trans P.wy
  have hu := P.uw.trans P.wy
  have hq : Rate P.y (fun z => Q.eval z)
      (0+P.L.rate P.y+P.M.rate P.y+2*(1/(P.y-P.v))+2*(1/(P.y-P.u))) := by
    simp_rw [P.second]
    exact ((((Rate.constant _).mul (pair_rate h₁)).mul
      (pair_rate h₂)).mul (Rate.linear hv.ne').square).mul (Rate.linear hu.ne').square
  have he : Rate P.y (fun z => P.E.eval z) (Middle.slope P.E P.y) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ (P.ew.pos _ P.yp).ne']
    exact P.E.hasDerivAt _
  have ht := ((Rate.constant P.p).mul ((((Rate.linear (P.rc.trans P.cy).ne').mul
    (Rate.linear P.cy.ne')).mul (Rate.linear P.dy.ne')).mul (Rate.linear P.yj.ne))).mul he
  have hz : Q.eval P.y+P.p*four P.toLayout P.y*P.E.eval P.y = 0 := by
    rw [← P.gap,P.first]
    simp [line]
  have hm : IsLocalMin (fun t => Q.eval t+P.p*four P.toLayout t*P.E.eval t) P.y := by
    filter_upwards with t
    rw [hz,← P.gap,P.first]
    exact mul_nonneg P.positive.le (sq_nonneg _)
  have h := hq.equal ht hm hz P.qy
  linear_combination h

end Sheets

end
end SPR.N8.Vertical
