import SPR.N8.Horizontal.Mapped

/-!
# The true even width on both sides of the odd pole
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Chord Middle

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)

theorem even_pos {t : ℝ} (hs : P.s < t) (hh : t < P.h) : 0 < even P.toLayout t := by
  have hr := ((P.ra.trans P.ac).trans (P.cv.trans P.vs)).trans hs
  have hl := hh.trans (P.hw.trans (P.wy.trans (P.yj.trans P.jl)))
  exact mul_pos (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hr)
    (sub_neg.mpr hs)) (sub_pos.mpr hh)) (sub_pos.mpr hl)

theorem from_s {t : ℝ} (hs : P.s < t) (hh : t < P.h)
    (h : P.f * upper P.toLayout P.s < P.E.eval P.s) :
    S.coeff 8 * even P.toLayout t * upper P.toLayout P.s < S.eval t := by
  have hp := P.vp.trans P.vs
  have hi := h.trans_le (P.ew.mono hp.le hs.le)
  have hx := mul_lt_mul_of_pos_left hi (mul_pos P.pp (P.even_pos hs hh))
  apply lt_of_lt_of_le _ (P.lower₁ _ (hp.trans hs))
  rw [P.top]
  convert hx using 1
  ac_rfl

theorem from_h {t : ℝ} (hs : P.s < t) (hh : t < P.h)
    (h : P.f * upper P.toLayout P.h < P.E.eval P.h) :
    S.coeff 8 * even P.toLayout t * upper P.toLayout P.h * t ^ 4 < Q.eval t * P.h ^ 4 := by
  have hp := (P.vp.trans P.vs).trans hs
  have hi := (mul_lt_mul_of_pos_right h (pow_pos hp 4)).trans_le
    (Infinity.growth P.ew.degree P.ew.coeff hp.le hh.le)
  have hx := mul_lt_mul_of_pos_left hi (mul_pos P.pp (P.even_pos hs hh))
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (P.lower₀ _ hp)
    (pow_nonneg (hp.trans hh).le 4))
  rw [P.top]
  convert hx using 1 <;> ac_rfl

end Data

end
end SPR.N8.Horizontal
