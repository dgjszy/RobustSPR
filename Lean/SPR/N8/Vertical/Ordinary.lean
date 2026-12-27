import SPR.N8.Vertical.Mapped

/-!
# The physical lower bounds between the two weak odd roots
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Twin

namespace Sheets

variable {S Q : ℝ[X]} (P : Sheets S Q)

theorem third_pos {t : ℝ} (hs : P.s < t) (hh : t < P.h) :
    0 < third P.toLayout t :=
  mul_pos (mul_pos_of_neg_of_neg
    (sub_neg.mpr (P.ia.trans (P.ac.trans (P.cv.trans (P.vs.trans hs))))) (sub_neg.mpr hs))
      (sub_pos.mpr hh)

theorem from_s {t : ℝ} (hs : P.s < t) (hh : t < P.h)
    (h : P.q * upper P.toLayout P.s < P.D.eval P.s) :
    P.m₀ * P.q * (third P.toLayout t * t) * upper P.toLayout P.s < Q.eval t := by
  have hp := P.vp.trans P.vs
  have hi := h.trans_le (P.dw.mono hp.le hs.le)
  have hx := mul_lt_mul_of_pos_left hi (mul_pos (hp.trans hs) (mul_pos P.mp (P.third_pos hs hh)))
  apply lt_of_lt_of_le _ (P.lower₁ _ (hp.trans hs))
  convert hx using 1
  ac_rfl

theorem from_h {t : ℝ} (hs : P.s < t) (hh : t < P.h)
    (h : P.q * upper P.toLayout P.h < P.D.eval P.h) :
    P.m₀ * P.q * (third P.toLayout t * t) * upper P.toLayout P.h * t ^ 3 < S.eval t * P.h ^ 3 := by
  have hp := (P.vp.trans P.vs).trans hs
  have hi := (mul_lt_mul_of_pos_right h (pow_pos hp 3)).trans_le
    (Infinity.growth P.dd P.dw.coeff hp.le hh.le)
  have hx := mul_lt_mul_of_pos_left hi (mul_pos hp (mul_pos P.mp (P.third_pos hs hh)))
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (P.lower₀ _ hp)
    (pow_nonneg (hp.trans hh).le 3))
  convert hx using 1 <;> ac_rfl

end Sheets

end
end SPR.N8.Vertical
