import SPR.N9.FreeLoss.Difference

/-!
# A single square at each pole bounds the change of the early quotient
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def shapeLoss (t : ℝ) :=
  C.increment * (C.q - C.v) * C.shapePair C.v / (C.shapePair t * C.shapePair C.q)

theorem shapeLoss_pos {t : ℝ} (ht : C.v ≤ t) : 0 < C.shapeLoss t :=
  div_pos (mul_pos (mul_pos C.increment_pos (sub_pos.mpr C.vq)) (C.shapePair_pos le_rfl))
    (mul_pos (C.shapePair_pos ht) (C.shapePair_pos C.vq.le))

private theorem pole_square {t a u : ℝ} (ha : a < C.v)
    (hu : u ^ 2 * (C.q - C.v) ≤ t - C.v) :
    (C.q - C.v) * (1 + u) ^ 2 * (C.v - a) ≤ (t - a) * (C.q - a) := by
  have h := mul_le_mul_of_nonneg_right hu (sub_pos.mpr (ha.trans C.vq)).le
  linarith only [h,sq_nonneg (C.v - a - u * (C.q - C.v))]

/-- u can be any rational lower bound on the square root. -/
theorem shapeLoss_square {t u : ℝ} (ht : C.v ≤ t) (hp : 0 ≤ u)
    (hu : u ^ 2 * (C.q - C.v) ≤ t - C.v) :
    C.shapeLoss t ≤ C.increment / ((C.q - C.v) * (1 + u) ^ 4) := by
  have hq := sub_pos.mpr C.vq
  have hc := sub_pos.mpr C.cv
  have hξ := sub_pos.mpr C.ξv
  have hn := mul_le_mul (C.pole_square C.cv hu) (C.pole_square C.ξv hu)
    (by positivity) (mul_pos (sub_pos.mpr (C.cv.trans_le ht)) (sub_pos.mpr (C.cv.trans C.vq))).le
  rw [shapeLoss,div_le_div_iff₀ (mul_pos (C.shapePair_pos ht) (C.shapePair_pos C.vq.le))
    (by positivity)]
  unfold shapePair
  linarith only [mul_le_mul_of_nonneg_left hn C.increment_pos.le]

theorem shapeLoss_simple {t : ℝ} (ht : C.v ≤ t) :
    C.shapeLoss t < C.increment / (C.q - C.ξ) := by
  have hx := sub_pos.mpr (C.ξv.trans C.vq)
  have hc := sub_pos.mpr C.cv
  have hm : C.shapePair C.v ≤ C.shapePair t := mul_le_mul
    (sub_le_sub_right ht C.c) (sub_le_sub_right ht C.ξ) (sub_pos.mpr C.ξv).le
    (sub_pos.mpr (C.cv.trans_le ht)).le
  have hh := mul_lt_mul (sub_lt_sub_left C.cv C.q) hm (C.shapePair_pos le_rfl)
    (sub_pos.mpr (C.cv.trans C.vq)).le
  rw [shapeLoss,div_lt_div_iff₀ (mul_pos (C.shapePair_pos ht) (C.shapePair_pos C.vq.le)) hx]
  unfold shapePair at hh ⊢
  linarith only [mul_lt_mul_of_pos_left hh (mul_pos hx C.increment_pos)]

theorem shape_compare {t : ℝ} (ht : C.v ≤ t) (hq : t < C.q) :
    (C.upperShape C.q - C.upperShape t) * (C.q - C.v) < C.shapeLoss t * (C.q - t) := by
  have he := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr C.vq.le)
  have ha := (C.shape_cut ht hq).trans_le (mul_le_mul_of_nonneg_left
    (sub_le_self _ he) (mul_pos C.increment_pos (sub_pos.mpr hq)).le)
  rw [shapeLoss,div_mul_eq_mul_div,lt_div_iff₀
    (mul_pos (C.shapePair_pos ht) (C.shapePair_pos C.vq.le))]
  linarith only [mul_lt_mul_of_pos_right ha (sub_pos.mpr C.vq)]


end SPR.N9.FreePin.Layout
end
