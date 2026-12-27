import SPR.N9.Horizontal.Joint

/-!
# Two rates of the same residual, with both ordinary widths unchanged
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Tangent

noncomputable section

variable (L : Layout 5)

open Tilt

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h


theorem initial_rate :
    1 / L.a + (1 / (L.u - L.a) - 1 / (L.j - L.a)) <
      p.derivative.eval L.a / p.eval L.a := by
  have he := h.log_joint L.low.pos (L.low.zero true false (by decide) (by decide))
    (L.one_pos L.low) L.ac.ne (L.ac.trans L.cd).ne (L.ac.trans L.cj).ne
    (L.ac.trans L.cz).ne (L.ab.trans L.bu).ne (L.ab.trans L.bv).ne
  rw [← neg_sub L.c L.a,← neg_sub L.d L.a,← neg_sub L.u L.a,
    ← neg_sub L.v L.a,← neg_sub L.j L.a,← neg_sub L.z L.a] at he
  simp only [div_neg] at he
  have hw := (Jet.limit (L.valid.widths true) L.W_degree L.low.pos
    (L.valid.pos true _ L.low.pos)).1
  have hd := L.deficit_pair
  unfold deficit Tangent.gap at hd
  have ho : 1 / (L.c-L.a) + 1 / (L.z-L.a) < 1 / (L.u-L.a) + 1 / (L.v-L.a) := by
    apply (mul_lt_mul_iff_right₀ (sub_pos.mpr L.ab)).mp
    simpa only [mul_add,← mul_div_assoc,mul_one] using hd
  have hv := div_lt_div_of_pos_left (zero_lt_one' ℝ) (sub_pos.mpr (L.ab.trans L.bv))
    (sub_lt_sub_right L.vd L.a)
  linarith! only [he,hw,ho,hv]

theorem start_rate : 1 / L.a < p.derivative.eval L.a / p.eval L.a := by
  have hu := div_lt_div_of_pos_left (zero_lt_one' ℝ) (sub_pos.mpr (L.ab.trans L.bu))
    (sub_lt_sub_right (L.uv.trans (L.vγ.trans L.γj)) L.a)
  exact (lt_add_of_pos_right _ (sub_pos.mpr hu)).trans h.initial_rate

theorem right_rate :
    p.derivative.eval L.y / p.eval L.y <
      1 / L.y + (1 / (L.y - L.c) + 1 / (L.y - L.d)) + 4 / L.y -
        2 / (L.y - L.u) - 2 / (L.y - L.v) := by
  have hy := L.vx₅.trans L.xy₅
  have hz := L.yj.trans L.cz₅
  have he := h.log_joint L.last.pos (L.last.zero true false (by decide) (by decide))
    L.y_pos L.cy₅.ne' L.dy₅.ne' L.yj.ne hz.ne (L.uv.trans hy).ne' hy.ne'
  have hw := (Jet.limit (L.valid.widths true) L.W_degree L.last.pos
    (L.valid.pos true _ L.last.pos)).2
  have hj := div_neg_of_pos_of_neg (zero_lt_one' ℝ) (sub_neg.mpr L.yj)
  have hh := div_neg_of_pos_of_neg (zero_lt_one' ℝ) (sub_neg.mpr hz)
  simp only [div_eq_mul_inv] at he hw hj hh ⊢
  linarith! only [he,hw,hj,hh]

end Residual


end
end SPR.N9.Crown.Layout


