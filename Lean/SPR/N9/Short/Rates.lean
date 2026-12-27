import SPR.N9.Short.Contact

/-!
# The two logarithmic slopes on the cubic odd axis
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio

noncomputable section

variable {m : ℕ} (L : Layout m)


open Tilt

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem initial_rate :
    1 / L.a + (1 / (L.u - L.a) - 1 / (L.j - L.a)) <
      p.derivative.eval L.a / p.eval L.a := by
  have he := h.log_joint L.low.pos (L.low.zero true false (by decide) (by decide))
    (L.one_pos L.low) L.ac.ne (L.ac.trans L.cd).ne (L.ac.trans L.cj).ne
    (L.ab.trans L.bu).ne (L.ab.trans L.bv).ne
  rw [← neg_sub L.c L.a,← neg_sub L.d L.a,← neg_sub L.u L.a,
    ← neg_sub L.v L.a,← neg_sub L.j L.a] at he
  simp only [div_neg] at he
  have hw := (Jet.limit (L.valid.widths true) L.W_degree L.low.pos
    (L.valid.pos true _ L.low.pos)).1
  have ho : 1 / (L.c-L.a) < 1 / (L.u-L.a) + 1 / (L.v-L.a) := by
    have h₁ := sub_pos.mpr L.ac
    have h₂ := sub_pos.mpr (L.ab.trans L.bu)
    have h₃ := sub_pos.mpr (L.ab.trans L.bv)
    field_simp
    linarith only [L.small,mul_pos h₁ (sub_pos.mpr L.ab)]
  have hv := div_lt_div_of_pos_left (zero_lt_one' ℝ) (sub_pos.mpr (L.ab.trans L.bv))
    (sub_lt_sub_right L.vd L.a)
  linarith! only [he,hw,ho,hv]

theorem start_rate : 1 / L.a < p.derivative.eval L.a / p.eval L.a := by
  have hu := div_lt_div_of_pos_left (zero_lt_one' ℝ) (sub_pos.mpr (L.ab.trans L.bu))
    (sub_lt_sub_right (L.uv.trans (L.vγ.trans L.γj)) L.a)
  exact (lt_add_of_pos_right _ (sub_pos.mpr hu)).trans h.initial_rate

end Residual

namespace Residual

variable {L : Layout 5} {p : ℝ[X]} (h : L.Residual p)
include h

theorem right_rate :
    p.derivative.eval L.y / p.eval L.y <
      1 / L.y + (1 / (L.y - L.c) + 1 / (L.y - L.d)) + 4 / L.y -
        2 / (L.y - L.u) - 2 / (L.y - L.v) := by
  have hy := L.vx₅.trans L.xy₅
  have he := h.log_joint L.last.pos (L.last.zero true false (by decide) (by decide))
    L.y_pos L.cy₅.ne' L.dy₅.ne' L.yj.ne (L.uv.trans hy).ne' hy.ne'
  have hw := (Jet.limit (L.valid.widths true) L.W_degree L.last.pos
    (L.valid.pos true _ L.last.pos)).2
  have hj := div_neg_of_pos_of_neg (zero_lt_one' ℝ) (sub_neg.mpr L.yj)
  simp only [div_eq_mul_inv] at he hw hj ⊢
  linarith! only [he,hw,hj]

theorem center_cost :
    L.A * ((L.d - L.c) * (L.x - L.c) * (L.j - L.c)^2) < p.eval L.c := by
  have hA := L.A_pos
  have hr := L.ra
  have ha := L.ac
  have hg := L.xγ
  have hw := L.cx₅
  have hj := L.cj
  have hk := L.jl
  have hp := L.αb
  have hb := L.bc
  have hd := L.cd
  have hh := L.dh
  have hz := L.jζ
  have hu := L.cu
  have hi := L.ui.trans L.iβ
  have hv := L.cv
  have hs := L.vs
  have h₁ := L.rc
  have h₂ := L.cγ
  have h₃ := L.cl
  have h₄ := L.αc
  have h₅ := L.cd.trans L.dh
  have h₆ := L.cζ
  have h₇ := L.cu.trans hi
  have h₈ := L.cv.trans L.vs
  have hm : L.A*(L.c-L.a)*(L.x-L.c)*(L.j-L.c)*(L.c-L.b)*(L.d-L.c)*(L.j-L.c)*
      (L.u-L.c)*(L.v-L.c) < L.Q.eval L.c := by
    rw [L.at_c]
    gcongr
  rw [h.factor,eval_mul,eval_pow,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,
    ← neg_sub L.u L.c,← neg_sub L.v L.c,neg_mul_neg] at hm
  have ht := mul_pos (sub_pos.mpr L.cu) (sub_pos.mpr L.cv)
  have hq := (mul_lt_mul_iff_right₀ ht).mp (show
      (L.u-L.c)*(L.v-L.c)*(L.A*((L.d-L.c)*(L.x-L.c)*(L.j-L.c)^2)*
        ((L.c-L.a)*(L.c-L.b))) < (L.u-L.c)*(L.v-L.c)*((L.u-L.c)*(L.v-L.c)*p.eval L.c) by
    convert hm using 1 <;> ring)
  apply (mul_lt_mul_iff_left₀ ht).mp
  rw [mul_comm (p.eval _)]
  apply lt_trans _ hq
  exact mul_lt_mul_of_pos_left L.small (mul_pos hA (mul_pos
    (mul_pos (sub_pos.mpr hd) (sub_pos.mpr hw)) (sq_pos_of_pos (sub_pos.mpr hj))))

end Residual

end
end SPR.N9.Short.Layout

