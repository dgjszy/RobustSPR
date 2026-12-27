import SPR.N9.Hub.Triangle
import SPR.N9.Hub.Regular

/-!
# The same middle pair cannot have both outer products long
-/

namespace SPR.N9.Hub

noncomputable section


open Normal Ratio

variable {D : Data} (h : D.Valid)

include h in
theorem left_bill
    (a : Pin D 2 false) (b : Pin D 2 true) (u : Pin D 3 false)
    (v : Pin D 3 true) (x : Pin D 4 false) (y : Pin D 4 true) :
    step x.t y.t (D.w 3) + step x.t y.t (D.z false false 1) ≤ step x.t y.t (D.w 4) := by
  let B := triple h a b u v x y
  have hz : (B.h-B.d)*(B.k-B.d) < (B.d-B.u)*(B.d-B.v) := separation h a b u v x y
  apply triple_step B.shape.sd (B.shape.iv.trans B.shape.vd) B.shape.dx B.shape.xy
  refine le_trans ?_ (hz.le.trans ?_)
  · rw [mul_comm (B.h-B.d)]
    exact mul_le_mul (sub_le_sub_right B.shape.xk.le B.d) (sub_le_sub_right B.shape.yh.le B.d)
      (sub_pos.mpr (B.shape.dx.trans B.shape.xy)).le
      (sub_pos.mpr (B.shape.dx.trans B.shape.xk)).le
  exact mul_le_mul (sub_le_sub_left B.shape.su.le B.d) (sub_le_sub_left B.shape.iv.le B.d)
    (sub_pos.mpr B.shape.vd).le (sub_pos.mpr B.shape.sd).le

include h in
theorem impossible (a : Pin D 2 false) (b : Pin D 2 true)
    (u : Pin D 3 false) (v : Pin D 3 true) (x : Pin D 4 false) (y : Pin D 4 true)
    (p : Pin D 5 false) (q : Pin D 5 true) (r : Pin D 6 false) (s : Pin D 6 true) : False :=
  conflict h x y (left_bill h a b u v x y)
    (left_bill h.flip
      (Pin.reverse h (by decide) (by decide) s) (Pin.reverse h (by decide) (by decide) r)
      (Pin.reverse h (by decide) (by decide) q) (Pin.reverse h (by decide) (by decide) p)
      (Pin.reverse h (by decide) (by decide) y) (Pin.reverse h (by decide) (by decide) x))

end
end SPR.N9.Hub

