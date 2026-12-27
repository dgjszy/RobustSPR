import SPR.N9.Span.Cost
import SPR.N9.Span.Circle
import SPR.N9.Prism.Model

/-!
# The actual shift produces the two window data
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

open SPR.N8.Horizontal (even upper)

theorem prism_gap (t : ℝ) :
    L.Q.eval t = L.R.eval t + ((L.D.P false).coeff 3 *
      SPR.N8.Horizontal.third L.geometry t) * L.W.eval t := by
  rw [← L.R_eq,eval_sub,eval_mul,eval_mul,eval_C]
  nth_rw 1 [L.valid.lo_factor]
  simp only [eval_mul,eval_C,eval_sub,eval_X]
  change L.Q.eval t = L.Q.eval t -
    -1 * ((L.D.P false).coeff 3*((t-L.c)*(t-L.d)*(t-L.j))) * L.W.eval t +
      ((L.D.P false).coeff 3*((L.c-t)*(L.d-t)*(L.j-t))) * L.W.eval t
  ring

theorem lower_cost {t : ℝ} (ht : L.F₀.eval t < 0) :
    L.F.coeff 4 * upper L.geometry t < L.E.eval t := by
  rw [← L.edge_value,E,Data.W,eval_sub]
  exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ ht)

theorem near_cost (f : Pin L.D 4 false) :
    L.F.coeff 4 * upper L.geometry L.s < L.E.eval L.s := by
  apply L.lower_cost
  exact L.valid.second true false
    (L.α₀τ.trans (L.τa.trans (L.ab.trans (L.bv.trans L.vs))))
    ((f.left 4 (by decide) (by decide)).trans (f.before true false 1 (by decide) (by decide)))

theorem far_cost (g : Pin L.D 5 true) :
    L.F.coeff 4 * upper L.geometry L.h < L.E.eval L.h := by
  apply L.lower_cost
  have hx : L.γ₀ < L.h := (g.after true false 2 (by decide) (by decide)).trans
    (g.right 6 (by decide) (by decide))
  have hy := L.hx.trans (L.xγ.trans (L.γj.trans (L.jζ.trans L.ζζ₀)))
  have hb := L.β₀k.trans (L.kk₀.trans L.k₀h)
  rw [F₀,L.valid.edge_eval]
  exact mul_neg_of_pos_of_neg (L.valid.top _ _)
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr
      (L.α₀τ.trans (L.τa.trans (L.ad.trans L.dh)))) (sub_pos.mpr hb))
      (sub_pos.mpr hx)) (sub_neg.mpr hy))

namespace Residual
variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

def model (S : Prism.Split p) : Prism.Model L.Q L.R where
  toLayout := L.geometry
  L := S.A
  M := S.B
  E := L.E
  D := L.W
  m := (L.D.P false).coeff 3
  f := L.F.coeff 4
  p := L.X₀.coeff 4
  pp := L.valid.lead
  fp := L.valid.top true true
  mp := L.cubic_pos
  sp := L.lead.trans_gt L.intercept_pos
  qp := L.intercept_pos
  early := h.starts_left S
  late := h.ends_right S
  outer := h.outside S
  disk := h.disk S
  bound := h.right S
  ew := ⟨(natDegree_sub_le _ _).trans
    (max_le (L.valid.deg true true) (L.valid.deg true false)),
    L.valid.widths true,L.valid.pos true⟩
  dpay := L.valid.pos false
  dmono := fun hx hy => L.valid.width_mono false hx hy
  square := by
    intro t
    rw [L.lower_eval]
    change L.intercept * _ = L.intercept * ((L.a-t)^2*(L.b-t)^2*(L.x-t)^2*(L.y-t)^2)
    ring
  ordered_factor := by
    intro t
    rw [h.fitted S]
    change _ = L.Q.coeff 8*((L.u-t)^2*(L.v-t)^2*S.A.val t*S.B.val t)
    ring
  gap := L.prism_gap
  at_c := L.physical L.cc
  at_d := L.physical L.dd
  lower₀ := L.lower_sheet true
  lower₁ := L.lower_sheet false

end Residual
end
end SPR.N9.Span.Layout

