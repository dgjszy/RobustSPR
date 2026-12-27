import SPR.N9.Prism.Radius
import SPR.N9.Prism.Cost
import SPR.N9.Prism.Model

/-!
# Building all projected data from one nonic realization
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio Prism

noncomputable section

variable (L : Layout 5)


open SPR.N8.Horizontal (even upper)

theorem prism_gap (t : ℝ) :
    L.Q.eval t = L.R.eval t + t * (-(L.D.P true).coeff 3 *
      SPR.N8.Horizontal.third L.geometry t) * L.W.eval t := by
  rw [← L.R_eq,eval_sub,eval_mul,eval_mul,eval_X]
  nth_rw 1 [L.valid.cubic]
  simp only [eval_mul,eval_C,eval_sub,eval_X]
  change L.Q.eval t = L.Q.eval t -
    t * ((L.D.P true).coeff 3*((t-L.c)*(t-L.d)*(t-L.j))) * L.W.eval t +
      t * (-(L.D.P true).coeff 3*((L.c-t)*(L.d-t)*(L.j-t))) * L.W.eval t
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

theorem outside (S : Prism.Split p) : S.B.val L.d < S.B.val L.c := by
  by_contra! he
  have hi : S.A.val L.c ≤ S.A.val L.d := by
    rw [← sub_nonneg,S.A.delta]
    exact mul_nonneg (sub_nonneg.mpr L.cd.le)
      (by linarith only [h.starts_left S,L.ac,L.cd])
  have hg := h.descends
  rw [S.equation,S.equation] at hg
  exact hg.not_ge (mul_le_mul (mul_le_mul_of_nonneg_left hi S.qp.le) he
    (S.B.nn L.cp.le) (mul_nonneg S.qp.le (S.A.nn L.dp.le)))

def model (S : Prism.Split p) : Prism.Model L.Q L.R where
  toLayout := L.geometry
  L := S.A
  M := S.B
  E := L.E
  D := X * L.W
  m := -(L.D.P true).coeff 3
  f := L.F.coeff 4
  p := (L.D.P false).coeff 4
  pp := L.valid.lead
  fp := L.valid.top false true
  mp := neg_pos.mpr L.neg
  sp := h.terms.top.trans_gt S.qp
  qp := L.intercept_pos
  early := h.starts_left S
  late := h.ends_right S
  outer := h.outside S
  disk := (h.second S).2
  bound := (h.second S).1
  ew := ⟨(natDegree_sub_le _ _).trans
    (max_le (L.valid.edge false true) (L.valid.edge false false)),
    L.valid.widths false,L.valid.pos false⟩
  dpay := by
    intro t ht
    rw [eval_mul,eval_X]
    exact mul_pos ht (L.valid.pos true _ ht)
  dmono := by
    intro x y hx hxy
    rw [eval_mul,eval_X,eval_mul,eval_X]
    exact mul_le_mul hxy (L.valid.width_mono true hx hxy) (L.valid.pos true _ hx).le
      (hx.le.trans hxy)
  square := by
    intro t
    rw [L.lower_eval]
    change L.intercept * _ = L.intercept * ((L.a-t)^2*(L.b-t)^2*(L.x-t)^2*(L.y-t)^2)
    ring
  ordered_factor := by
    intro t
    rw [h.terms.top,h.factor,eval_mul,eval_pow,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,
      S.equation]
    change _ = p.coeff 4*((L.u-t)^2*(L.v-t)^2*S.A.val t*S.B.val t)
    ring
  gap := by
    intro t
    rw [L.prism_gap,eval_mul,eval_X]
    ring
  at_c := L.physical L.cc
  at_d := L.physical L.dd
  lower₀ := L.lower_sheet false
  lower₁ := L.lower_sheet true

end Residual

end
end SPR.N9.Short.Layout

