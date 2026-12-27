import SPR.N9.Span.Contact
import SPR.N9.Span.Early

/-!
# Early growth and the end derivative bound
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

open Tilt

namespace Residual
variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

omit h in
theorem half :
    1 / (L.c-L.a) < 1 / (L.u-L.a) + 1 / (L.v-L.a) := by
    have h₁ := sub_pos.mpr L.ac
    have h₂ := sub_pos.mpr (L.ab.trans L.bu)
    have h₃ := sub_pos.mpr (L.ab.trans L.bv)
    field_simp
    linarith only [L.small,mul_pos h₁ (sub_pos.mpr L.ab)]

theorem log_start :
    2 / (L.u-L.a) + 2 / (L.v-L.a) - 1 / (L.c-L.a) - 1 / (L.d-L.a) - 1 / (L.j-L.a) ≤
    p.derivative.eval L.a / p.eval L.a := by
  have he := h.log_joint L.low.pos (L.low.zero true true (by decide) (by decide))
    (L.two_pos L.low) L.ac.ne (L.ac.trans L.cd).ne (L.ac.trans L.cj).ne
    (L.ab.trans L.bu).ne (L.ab.trans L.bv).ne
  rw [← neg_sub L.c L.a,← neg_sub L.d L.a,← neg_sub L.u L.a,
    ← neg_sub L.v L.a,← neg_sub L.j L.a] at he
  simp only [div_neg] at he
  have hw := (Jet.limit (L.valid.widths false) L.W_degree L.low.pos
    (L.valid.pos false _ L.low.pos)).1
  simp only [div_eq_mul_inv] at he hw ⊢
  linarith! only [he,hw]

theorem start_rate : 0 < p.derivative.eval L.a / p.eval L.a := by
  have h₁ := one_div_lt_one_div_of_lt (sub_pos.mpr (L.ab.trans L.bv)) (sub_lt_sub_right L.vd L.a)
  have h₂ := one_div_lt_one_div_of_lt (sub_pos.mpr (L.ab.trans L.bu))
    (sub_lt_sub_right (L.uv.trans (L.vx.trans (L.xy.trans L.yj))) L.a)
  have he := half (L := L)
  have hv := h.log_start
  simp only [div_eq_mul_inv] at he hv h₁ h₂ ⊢
  linarith only [he,hv,h₁,h₂]

theorem end_rate :
    p.derivative.eval L.y / p.eval L.y < 1 / (L.y-L.c) + 1 / (L.y-L.d) := by
  have hy := L.vx.trans L.xy
  have he := h.log_joint L.last.pos (L.last.zero true true (by decide) (by decide))
    L.y_pos L.cy.ne' L.dy.ne' L.yj.ne (L.uv.trans hy).ne' hy.ne'
  have hw := (Jet.limit (L.valid.widths false) L.W_degree L.last.pos
    (L.valid.pos false _ L.last.pos)).2
  have hj := div_neg_of_pos_of_neg (zero_lt_one' ℝ) (sub_neg.mpr L.yj)
  have hu := one_div_lt_one_div_of_lt (sub_pos.mpr (L.uv.trans hy))
    (sub_lt_self L.y L.m₁.pos)
  have hv := one_div_lt_one_div_of_lt (sub_pos.mpr hy) (sub_lt_self L.y L.m₂.pos)
  simp only [div_eq_mul_inv] at he hw hj hu hv ⊢
  linarith! only [he,hw,hj,hu,hv]

end Residual
end
end SPR.N9.Span.Layout

