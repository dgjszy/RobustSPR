import SPR.N9.Head.Tangent

/-!
# Lower bound from the first weak root

The leading coefficients of the two actual factors cancel against the
leading coefficient of the quartic. No zero of either width is divided out.
-/

namespace SPR.N9.Head.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

theorem cs : L.c < L.s := L.cu.trans (L.uv.trans L.vs)
theorem ck₀ : L.c < L.k₀ := L.ck.trans L.kk₀
theorem cn : L.c < L.n := L.ck₀.trans L.k₀n
theorem cβ : L.c < L.β := L.cu.trans (L.ui.trans L.iβ)
theorem cγ : L.c < L.γ := L.cx.trans (L.xy.trans L.yγ)
theorem cj : L.c < L.j := L.cγ.trans L.γj
theorem αc : L.α < L.c := L.αb.trans L.bc

def mass :=
  (L.c-L.r)*(L.s-L.c)*(L.h-L.c)*(L.l-L.c)*(L.c-L.α)*(L.β-L.c)*(L.ζ-L.c)

theorem mass_gt :
    (L.c-L.a)*(L.v-L.c)*(L.k₀-L.c)*(L.n-L.c)*(L.c-L.α)*(L.u-L.c)*(L.j-L.c) <
      L.mass := by
  have hr := L.ra.trans L.ac
  have hv := L.cu.trans L.uv
  have hs := L.cs
  have hh := L.ck₀.trans L.k₀h
  have hl := L.cn.trans L.nl
  have hm := L.cj.trans L.jζ
  have ha := L.αc
  have hk := L.ck₀
  have hn := L.cn
  have hu := L.cu
  have hβ := L.cβ
  have hj := L.cj
  have hc := L.ac
  have h₁ := L.ra
  have h₂ := L.vs
  have h₃ := L.k₀h
  have h₄ := L.nl
  have h₅ := L.ui.trans L.iβ
  have h₆ := L.jζ
  unfold mass
  gcongr

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem at_root :
    (L.u-L.c)^2*(L.v-L.c)^2*(L.j-L.c)*L.R p L.c = p.coeff 4 * L.mass := by
  have he : L.Q.eval L.c = (L.D.P true).eval L.c * L.F.eval L.c := by
    have hz : (L.D.P false).eval L.c = 0 := L.valid.weak false 3 (by decide)
      (by decide) (by decide)
    rw [Q,Data.Q,eval_add,eval_mul,hz,zero_mul,zero_add,eval_mul]
  rw [h.factor,eval_mul,eval_pow,eval_mul,eval_sub,eval_X,eval_C,eval_sub,eval_X,eval_C,
    L.valid.hi_eval,F,L.valid.edge_eval,← L.cancel_value p L.cγ,Envelope.eval_poles] at he
  apply mul_left_cancel₀ (sub_pos.mpr L.cγ).ne'
  rw [h.top]
  unfold mass R
  simp only [u,v,c,r,s,Layout.h,l,α,β,γ,ζ,j,F] at he ⊢
  convert he using 1 <;> ring

theorem root_floor :
    (L.c-L.a)*(L.k₀-L.c)*(L.n-L.c)*(L.c-L.α)*p.coeff 4 <
      (L.u-L.c)*(L.v-L.c)*L.R p L.c := by
  have hs := mul_lt_mul_of_pos_left L.mass_gt h.top_pos
  rw [← h.at_root] at hs
  apply (mul_lt_mul_iff_right₀ (mul_pos (mul_pos (sub_pos.mpr L.cu)
    (sub_pos.mpr (L.cu.trans L.uv))) (sub_pos.mpr L.cj))).mp
  convert hs using 1 <;> ring

theorem product :
    (L.c-L.α)*(L.k₀-L.c)*(L.n-L.c) < (1+4*L.B)*(L.c-L.a)*(L.u-L.c)*(L.v-L.c) := by
  have hp := mul_pos (sub_pos.mpr L.cu) (sub_pos.mpr (L.cu.trans L.uv))
  have hc := sub_pos.mpr L.ac
  have h₁ := mul_pos h.top_pos (sq_pos_of_pos hc)
  have hh := mul_lt_mul_of_pos_right (show 1+4*L.m < 1+4*L.B by linarith only [L.m_lt]) h₁
  rw [← mul_assoc,← mul_assoc] at hh
  have hw := h.root_floor.trans (mul_lt_mul_of_pos_left (h.cap.trans hh) hp)
  apply (mul_lt_mul_iff_right₀ (mul_pos hc h.top_pos)).mp
  convert hw using 1 <;> ring

end Residual

end
end SPR.N9.Head.Layout

