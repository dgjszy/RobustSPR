import SPR.N8.Bridge115.Bracket

/-!
# Strict price at every early weak root
-/

namespace SPR.N8.Bridge115

noncomputable section

open Polynomial Five

namespace Data.Reduction

variable {D : Data} (Q : D.Reduction)

theorem bracket :
    0 < 2*D.u-D.w-D.u*D.u ∧
      ∃ β ν, D.b < β ∧ D.x < ν ∧ Q.B β = 0 ∧ Q.B ν = 0 ∧
        ∀ t, t < β → 0 < Q.J t := by
  obtain ⟨β, ν, bβ, βθ, θν, mν, hβ, hν⟩ := Q.interval
  have ht := D.τb.trans bβ
  have hp := D.τp.trans_lt ht
  have hb : 0 ≤ Q.J β := by
    apply nonneg_of_mul_nonneg_right _ (D.wide β ht.le)
    rw [Q.right, hβ, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero]
    exact mul_nonneg (sq_nonneg _) (D.nn β hp)
  have hθ : Q.J D.θ ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (D.wide _ (ht.trans βθ).le)
    rw [Q.right, D.line, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact sub_nonpos.mpr (mul_nonneg (sq_nonneg _) (D.ray _ (hp.trans βθ)))
  have hn : 0 < Q.J ν := by
    apply pos_of_mul_pos_right _ (D.wide _ (D.τm.trans mν).le).le
    rw [Q.right, hν, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, D.line]
    exact mul_pos (sq_pos_of_pos (mul_pos D.up (sub_pos.mpr θν))) (D.last _ mν)
  have hh := bend Q.quad βθ θν hb hθ hn
  exact ⟨hh.1, β, ν, bβ, D.xm.trans mν, hβ, hν, hh.2⟩

theorem left_price {t : ℝ} (ht : 0 < t) (hz : D.X t = 0) (hv : D.V t ≠ 0)
    (hj : 0 < Q.J t) : D.E t < 2 * D.R t := by
  have hh := mul_pos (sq_pos_of_ne_zero hv) hj
  rw [← Q.left, residual, hz, zero_mul, sub_zero] at hh
  exact sub_pos.mp (pos_of_mul_pos_left hh (D.ray t ht))

/-- The weak root can also come after the first zero of B. -/
theorem price {t : ℝ} (ht : D.τ < t) (hx : t < D.x) (hz : D.X t = 0) :
    D.E t < 2 * D.R t := by
  obtain ⟨Q⟩ := D.reduce
  obtain ⟨_, β, ν, _, hν, hb, hn, hj⟩ := Q.bracket
  have hv : D.V t < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr ht) (sub_neg.mpr hx)
  rcases lt_or_ge t β with h | h
  · exact Q.left_price (D.τp.trans_lt ht) hz hv.ne (hj _ h)
  have hl := hx.trans hν
  obtain ⟨_, ⟨P, hd, he, hp⟩, hf⟩ := Form.pair (n := 0) Q.shape hb hn (h.trans_lt hl)
  have ht' : Q.B t ≤ 0 := by
    rw [hf, hp, eval_eq_sum_range' (show P.natDegree < 1 by omega)]
    simp only [Finset.sum_range_one, pow_zero, mul_one, he]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_neg.mpr hl).le) D.cut_pos.le
  have hr := mul_nonneg_of_nonpos_of_nonpos hv.le ht'
  rw [← Q.cut] at hr
  linarith only [hr, D.wide _ ht.le]

end Data.Reduction

end
end SPR.N8.Bridge115
