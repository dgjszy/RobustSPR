import SPR.N9.LinePrice.Bracket

/-!
# Weak-root price from a rising line

The quadratic cut may be affine. That boundary forces the other
quadratic to have positive leading coefficient.
-/
namespace SPR.N9.LinePrice.Data
noncomputable section

open SPR.N8

variable {D : Data} (Q : D.Reduction)

namespace Reduction

theorem nonnegative {t : ℝ} (ht : D.τ < t) (hx : t < D.x) (hp : 0 < Q.B t) :
    0 ≤ Q.J t := by
  obtain ⟨b, hb, hb', hz⟩ := Q.shape.down (hx.trans D.right) hp Q.pivot_cut
  have hj := Q.at_zero hz (D.wide _ (ht.trans hb).le)
  rcases lt_trichotomy D.w D.u with h | h | h
  · obtain ⟨v, hv, hv'⟩ := Q.last_zero h
    apply before Q.quad _ hb hb' hj Q.at_pivot
    have hbv := hb'.trans hv
    apply nonneg_of_mul_nonneg_left _ (mul_pos (mul_pos (sub_pos.mpr hb')
      (sub_pos.mpr hv)) (sub_pos.mpr hbv))
    rw [← chord Q.quad]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (sub_pos.mpr hbv).le Q.at_pivot).trans (add_nonneg
        (mul_nonneg (sub_pos.mpr hv).le hj) (mul_nonneg (sub_pos.mpr hb').le hv')))
  · apply before Q.quad _ hb hb' hj Q.at_pivot
    have hm := mul_pos D.up (sub_pos.mpr (h ▸ D.w1 : D.u < D.k))
    rw [h]
    linarith only [hm]
  rcases le_total 0 ((2 * D.u - D.w) * D.k - D.u * D.u) with hc | hc
  · exact before Q.quad hc hb hb' hj Q.at_pivot
  have ha : 0 < Q.B (min D.a t) := by
    rcases min_choice D.a t with e | e
    · rw [e]
      exact Q.initial_cut
    · rwa [e]
  obtain ⟨v, hv, hv'⟩ := earlier Q.shape (sub_neg.mpr h) (min D.a t)
  obtain ⟨u, _, hu, hu'⟩ := Q.shape.root hv hv' ha
  exact inside Q.quad hc (lt_min_iff.mp hu).2 hb (Q.earlier_zero hu' (lt_min_iff.mp hu).1) hj

end Reduction

/-- No assumption comparing the slope to the width's leading coefficient. -/
theorem price (D : Data) {t : ℝ} (ht : D.τ < t) (hx : t < D.x)
    (hz : D.X t = 0) (hl : 0 < D.L t) : D.E t ≤ 2 * D.R t := by
  obtain ⟨Q⟩ := D.reduce
  have hv : D.V t < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr ht) (sub_neg.mpr hx)
  rcases le_or_gt (Q.B t) 0 with h | h
  · have hh := mul_nonneg_of_nonpos_of_nonpos hv.le h
    rw [← Q.cut] at hh
    linarith only [hh, D.wide t ht.le]
  have hj := mul_nonneg (sq_nonneg (D.V t)) (Q.nonnegative ht hx h)
  rw [← Q.left, residual, hz, zero_mul, sub_zero] at hj
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hj hl)

end
end SPR.N9.LinePrice.Data
