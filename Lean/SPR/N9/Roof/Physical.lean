import SPR.N9.Roof.Cost
import SPR.N9.Roof.Model

/-!
# Building all projected data from one nonic realization
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Roof

noncomputable section

variable (L : Layout 5)


open SPR.N8.Horizontal (even upper)

theorem upper_gap (t : ℝ) :
    L.Q.eval t = L.R.eval t +
      (t * (L.D.P true).coeff 4 * SPR.N8.Horizontal.third L.geometry t) *
        (L.z-t) * L.W.eval t := by
  rw [← L.R_eq,eval_sub,eval_mul,eval_mul,eval_X,L.valid.weak_eval]
  change L.Q.eval t = L.Q.eval t -
    t * ((L.D.P true).coeff 4*((t-L.c)*(t-L.d)*(t-L.j)*(t-L.z))) * L.W.eval t +
    (t*(L.D.P true).coeff 4*((L.c-t)*(L.d-t)*(L.j-t)))*(L.z-t)*L.W.eval t
  ring

theorem lower_cost {t : ℝ} (ht : L.F₀.eval t < 0) :
    L.F.coeff 4 * upper L.geometry t < L.E.eval t := by
  rw [← L.edge_value,E,Data.W,eval_sub]
  exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ ht)

theorem near_cost (f : Pin L.D 3 false) :
    L.F.coeff 4 * upper L.geometry L.s < L.E.eval L.s := by
  apply L.lower_cost
  exact L.valid.second false false
    (L.α₀α.trans (L.αb.trans (L.bv.trans L.vs)))
    ((f.left 3 (by decide) (by decide)).trans (f.before false false 1 (by decide) (by decide)))

theorem far_cost (g : Pin L.D 4 true) :
    L.F.coeff 4 * upper L.geometry L.h < L.E.eval L.h := by
  apply L.lower_cost
  have hx := (L.γg₄ g).trans (L.gh₄ g)
  have hy := L.hx.trans (L.xγ.trans (L.γj.trans (L.jζ.trans L.ζζ₀)))
  rw [F₀,L.valid.edge_eval]
  exact mul_neg_of_pos_of_neg (L.valid.top _ _)
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr
      (L.α₀α.trans (L.αd.trans L.dh))) (sub_pos.mpr (L.βd₄.trans L.dh)))
      (sub_pos.mpr hx)) (sub_neg.mpr hy))

namespace Residual
variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

def model (S : Tilt.Split p) : Roof.Model L.Q L.R where
  toLayout := L.geometry
  L := S.A
  M := S.B
  E := L.E
  D := L.W
  m := (L.D.P true).coeff 4
  f := L.F.coeff 4
  p := (L.D.P false).coeff 4
  pp := L.valid.lead false
  fp := L.valid.top false true
  mp := L.valid.lead true
  U := ⟨L.lower,L.intercept,L.lower_pos,L.intercept_pos⟩
  V := ⟨p.coeff 5,p.coeff 5*S.θ,S.qp,mul_pos S.qp S.tp⟩
  z := L.z
  lz := L.lz
  δz := L.ζz
  rise := L.anchor_lt
  early := h.starts S
  late := h.suffix S
  outer := h.outside S
  disk := (h.second S).2
  bound := (h.second S).1
  ew := ⟨(natDegree_sub_le _ _).trans
    (max_le (L.valid.edge false true) (L.valid.edge false false)),
    L.valid.widths false,L.valid.pos false⟩
  dpay := L.valid.pos true
  dmono := fun hx hxy ↦ L.valid.width_mono true hx hxy
  square := by
    intro t
    rw [L.lower_eval]
    change _ = (L.lower*t+L.intercept)*((L.a-t)^2*(L.b-t)^2*(L.x-t)^2*(L.y-t)^2)
    ring
  ordered_factor := by
    intro t
    rw [h.factor,eval_mul,eval_pow,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,
      S.equation]
    change _ = (p.coeff 5*t+p.coeff 5*S.θ)*((L.u-t)^2*(L.v-t)^2*S.A.val t*S.B.val t)
    ring
  gap := L.upper_gap
  at_c := L.physical L.cc
  at_d := L.physical L.dd
  lower₀ := L.lower_sheet false
  lower₁ := L.lower_sheet true

end Residual

end
end SPR.N9.Crown.Layout

