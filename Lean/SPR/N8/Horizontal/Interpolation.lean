import SPR.N8.Horizontal.Lagrange
import SPR.N8.Horizontal.Data

/-!
# The leading quartic term cannot be dropped
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Layout

variable (A : Layout)

theorem reading :
    A.d - A.c < -even A A.c / ((A.c - A.a) * (A.v - A.c) * (A.w - A.c))-
      even A A.d / ((A.d - A.a) * (A.d - A.v) * (A.w - A.d)) := by
  let P : ℝ[X] := (X-C A.r)*(X-C A.s)*((X-C A.h)*(X-C A.l))
  have ht := ((Twin.Top.linear A.r).mul (Twin.Top.linear A.s)).mul
    ((Twin.Top.linear A.h).mul (Twin.Top.linear A.l))
  have hp : P.natDegree ≤ 4 := ht.degree
  have he : P.coeff 4 = 1 := by simpa only [one_mul] using ht.lead
  have hf (t) : P.eval t = even A t := by
    simp only [P,eval_mul,eval_sub,eval_X,eval_C,even]
    ring
  rw [← hf,← hf]
  apply price P hp he A.ac A.cv A.vd A.dw
  · rw [hf]
    have hs := A.ac.trans (A.cv.trans A.vs)
    have hh := hs.trans (A.sd.trans A.dh)
    have hl := hh.trans (A.hw.trans (A.wy.trans (A.yj.trans A.jl)))
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr A.ra) (sub_pos.mpr hs))
        (sub_pos.mpr hh)) (sub_pos.mpr hl)
  · rw [hf]
    have hr := A.ra.trans (A.ac.trans A.cv)
    have hh := A.vd.trans A.dh
    have hl := hh.trans (A.hw.trans (A.wy.trans (A.yj.trans A.jl)))
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hr) (sub_pos.mpr A.vs))
        (sub_pos.mpr hh)) (sub_pos.mpr hl)
  · rw [hf]
    have hr := A.ra.trans (A.ab.trans A.bw)
    have hs := A.sd.trans A.dw
    have hl := A.wy.trans (A.yj.trans A.jl)
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr hr) (sub_neg.mpr hs))
        (sub_neg.mpr A.hw)) (sub_pos.mpr hl)

def first := (A.c-A.a)*(A.c-A.b)^2*(A.w-A.c)/((A.c-A.α)*(A.u-A.c)*(A.v-A.c))
def last := (A.d-A.a)*(A.d-A.b)^2*(A.w-A.d)/((A.d-A.α)*(A.d-A.u)*(A.d-A.v))

theorem first_pos : 0 < A.first :=
  div_pos (mul_pos (mul_pos (sub_pos.mpr A.ac) (sq_pos_of_pos (sub_pos.mpr A.bc)))
    (sub_pos.mpr A.cw)) (mul_pos (mul_pos (sub_pos.mpr A.αc) (sub_pos.mpr A.cu))
      (sub_pos.mpr A.cv))

theorem last_pos : 0 < A.last :=
  div_pos (mul_pos (mul_pos (sub_pos.mpr (A.ac.trans A.cd))
    (sq_pos_of_pos (sub_pos.mpr (A.bc.trans A.cd)))) (sub_pos.mpr A.dw))
    (mul_pos (mul_pos (sub_pos.mpr (A.αc.trans A.cd)) (sub_pos.mpr A.ud)) (sub_pos.mpr A.vd))

end Layout

end
end SPR.N8.Horizontal
