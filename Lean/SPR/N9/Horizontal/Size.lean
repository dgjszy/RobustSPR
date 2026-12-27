import SPR.N9.Horizontal.Exterior
import SPR.N9.Tilt.Against

/-!
# The central reading consumes the same leading coefficient as the upper slope
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Tangent

noncomputable section

variable (L : Layout 5)

open Tilt

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h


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

theorem rate_cap (S : Tilt.Split p) (hb : S.B.m < L.y) :
    S.rate L.c < L.A := by
  have h₁ := L.ui
  have h₂ := L.vk
  have h₃ := L.vd
  have h₄ := hb.trans L.yj
  have h₅ := hb.trans (L.yj.trans L.cz₅)
  have h₆ := L.uv.trans (L.vγ.trans L.γn)
  have h₇ := L.co
  have h₈ := S.tp
  have h₉ := S.A.pp
  have hc := L.rp.trans L.rc
  have hq := L.q_pos
  have he := h.coefficients.2
  rw [S.fourth,h.coefficients.1] at he
  unfold extra at he
  rw [Tilt.Split.rate,h.coefficients.1]
  have hr : 0 < L.q * (S.θ*S.A.p/L.c^2) := by positivity
  linarith only [he,hr,mul_pos hq (sub_pos.mpr h₁),mul_pos hq (sub_pos.mpr h₂),
    mul_pos hq (sub_pos.mpr h₃),mul_pos hq (sub_pos.mpr h₄),mul_pos hq (sub_pos.mpr h₅),
    mul_pos hq (sub_pos.mpr h₆),mul_pos hq (sub_pos.mpr h₇)]

end Residual


end
end SPR.N9.Crown.Layout


