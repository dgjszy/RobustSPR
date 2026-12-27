import SPR.N8.Horizontal.Lagrange

/-!
# A five-point obstruction for a quartic with zero constant

After division by X the fourth divided difference vanishes. Weak
inequalities suffice at four of the nodes.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

variable {r b u w j : ℝ}

theorem alternating (P : ℝ[X]) (hd : P.natDegree ≤ 4)
    (hz : P.eval 0 = 0) (hr : 0 < r) (hb : r < b) (hu : b < u) (hw : u < w) (hj : w < j)
    (p₁ : 0 ≤ P.eval r) (p₂ : P.eval b ≤ 0) (p₃ : 0 < P.eval u)
    (p₄ : P.eval w ≤ 0) (p₅ : 0 ≤ P.eval j) : False := by
  obtain ⟨Q,hQ⟩ := X_dvd_iff.mpr (show P.coeff 0 = 0 by rwa [coeff_zero_eq_eval_zero])
  have hi : Q.natDegree < 4 := by
    rw [hQ] at hd
    have hn : Q ≠ 0 := by intro h; simp [hQ,h] at p₃
    rw [natDegree_X_mul hn] at hd
    omega
  simp only [hQ,eval_mul,eval_X] at p₁ p₂ p₃ p₄ p₅
  have h₁ := hr.trans hb
  have h₂ := h₁.trans hu
  have h₃ := h₂.trans hw
  have h₄ := h₃.trans hj
  have e := Horizontal.leading Q hi.le hb hu hw hj
  rw [coeff_eq_zero_of_natDegree_lt hi] at e
  have e₁ := div_nonneg (nonneg_of_mul_nonneg_right p₁ hr)
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr hb) (sub_neg.mpr (hb.trans hu)))
      (sub_neg.mpr (hb.trans (hu.trans hw))))
      (sub_neg.mpr (hb.trans (hu.trans (hw.trans hj))))).le
  have e₂ := div_nonneg_of_nonpos (nonpos_of_mul_nonpos_right p₂ h₁)
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (sub_pos.mpr hb) (sub_neg.mpr hu))
      (sub_neg.mpr (hu.trans hw))) (sub_neg.mpr (hu.trans (hw.trans hj)))).le
  have e₃ := div_pos (pos_of_mul_pos_right p₃ h₂.le)
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos (sub_pos.mpr (hb.trans hu)) (sub_pos.mpr hu)) (sub_neg.mpr hw))
      (sub_neg.mpr (hw.trans hj)))
  have e₄ := div_nonneg_of_nonpos (nonpos_of_mul_nonpos_right p₄ h₃)
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr (hb.trans (hu.trans hw)))
      (sub_pos.mpr (hu.trans hw))) (sub_pos.mpr hw)) (sub_neg.mpr hj)).le
  have e₅ := div_nonneg (nonneg_of_mul_nonneg_right p₅ h₄)
    (mul_pos (mul_pos (mul_pos (sub_pos.mpr (hb.trans (hu.trans (hw.trans hj))))
      (sub_pos.mpr (hu.trans (hw.trans hj)))) (sub_pos.mpr (hw.trans hj))) (sub_pos.mpr hj)).le
  linarith only [e,e₁,e₂,e₃,e₄,e₅]

end
end SPR.N8.Vertical
