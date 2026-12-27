import SPR.N9.Beam.Floor
import SPR.N9.Beam.CapBudget

/-!
# Combining the two affine costs at the actual K and the actual q
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


theorem pivot_above (h : 97 / 100 ≤ P.lam) : pivotLine P.t < P.K := by
  have ht := Cap.pivot (P.long_lower h).le P.t1.le
  apply lt_of_mul_lt_mul_right _ (add_pos one_pos P.tp).le
  linarith only [P.lamK,ht,mul_le_mul_of_nonneg_right h P.tp.le]

theorem gain_above (h : 97 / 100 ≤ P.lam) :
    1 + P.O * (gainLine P.t - 1) < P.uplift := by
  have hm := add_pos P.lp P.ωp
  have he : gainLine P.t - 1 < P.q / (P.lam + P.ω) := by
    by_cases ht : gainLine P.t - 1 ≤ 0
    · exact ht.trans_lt (div_pos P.qp hm)
    have hh : P.t ^ 2 * (P.lam + P.ω) < P.t * (1 + P.t) := by
      linarith only [mul_lt_mul_of_pos_left P.lamt P.tp,
        mul_lt_mul_of_pos_left P.ω1 (pow_pos P.tp 2)]
    rw [lt_div_iff₀ hm]
    apply lt_of_mul_lt_mul_left _ (pow_pos P.tp 2).le
    linarith only [P.early_cost',Cap.gain (P.long_lower h).le P.t1.le,
      mul_lt_mul_of_pos_left hh (lt_of_not_ge ht)]
  rw [uplift,mul_div_assoc]
  linarith only [mul_lt_mul_of_pos_left he P.Op]

theorem coupled (h : 97 / 100 ≤ P.lam) :
    rootLine P.t ^ 2 / (1 - P.O) + (gainLine P.t / 4) / P.O < P.R := by
  have hs := Cap.root_small (P.long_lower h).le P.t1.le
  have hb := Cap.gain_small (P.long_lower h).le
  have hp := mul_lt_mul_of_pos_right (P.long_alpha h) (sub_pos.mpr P.OK)
  have he := P.pivot_above h
  have h₁ := mul_lt_mul_of_pos_right hs P.Op
  have h₂ := mul_lt_mul_of_pos_right hb P.ωp
  apply lt_of_mul_lt_mul_right _ P.Op.le
  apply lt_of_mul_lt_mul_left _ P.ωp.le
  rw [add_mul,div_mul_cancel₀ _ P.Op.ne',mul_add,
    ← mul_assoc P.ω P.R P.O,P.R_cost]
  change P.ω * (rootLine P.t ^ 2 / P.ω * P.O) + _ < _
  rw [← mul_assoc P.ω,mul_div_cancel₀ _ P.ωp.ne']
  unfold ω at *
  linarith only [hp,he,h₁,h₂]

theorem costly (h : 97 / 100 ≤ P.lam) : 1 + 2 * P.t ^ 2 < P.uplift * P.R := by
  have ht := (P.long_lower h).le
  have hg := Cap.gain_pos ht
  have hp : 0 < 1 + P.O * (gainLine P.t - 1) := by
    have h₁ := P.Op'.trans P.p1
    linarith only [h₁,mul_pos P.Op hg]
  exact (Cap.total ht P.t1.le).trans_le ((Cap.square hg.le P.Op (P.Op'.trans P.p1)).trans
    ((mul_le_mul_of_nonneg_left (P.coupled h).le hp.le).trans
      (mul_le_mul_of_nonneg_right (P.gain_above h).le P.Rp.le)))

end View

end
end SPR.N9.Beam

