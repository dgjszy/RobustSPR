import SPR.N8.Stack.Transport

/-!
# The two late even distances pay for the longest real point
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

def cost := B.χ A.y A.l*B.χ A.y A.n
def gross := (1+B.α*B.t)*B.ψ A.y A.v*B.χ A.y B.G
def base := B.ψ A.y A.i*B.χ A.y A.h

theorem middle : B.χ A.y B.top * B.gross < B.base * B.cost := by
  have he := B.pass
  unfold condition at he
  have hg := B.χpos A.xy (A.yh.trans B.hG)
  have hu := B.ψpos A.xy (A.uv.trans A.vx)
  apply lt_of_mul_lt_mul_left _ hu.le
  unfold gross base cost
  linarith only [mul_lt_mul_of_pos_right he hg,B.ledger]

theorem ytop : A.y < B.top := A.yN.trans_le (B.nl.trans B.lt')
theorem pp' : 0 < B.χ A.y B.top := B.χpos A.xy B.ytop
theorem bp' : 0 < B.base := mul_pos (B.ψpos A.xy (A.iv.trans A.vx)) (B.χpos A.xy A.yh)
theorem pay : B.base < B.gross := by
  have he := B.ψle A.xy A.iv.le A.vx
  have hp := B.ψpos A.xy A.vx
  have hn := B.χpos A.xy A.yh
  exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
    (he.trans_lt (lt_mul_of_one_lt_left hp (lt_add_of_pos_right _ (mul_pos B.αp B.tp))))
    (B.χle A.xy A.yh B.hG.le) hn
    (mul_pos (add_pos one_pos (mul_pos B.αp B.tp)) hp).le

theorem cost_gt : B.χ A.y B.top < B.cost := by
  apply lt_of_mul_lt_mul_left _ B.bp'.le
  rw [mul_comm B.base]
  exact (mul_lt_mul_of_pos_left B.pay B.pp').trans B.middle

theorem smaller {z : ℝ} (hz : A.y < z) : B.χ A.y z < 1 :=
  (div_lt_one (sub_pos.mpr (A.xy.trans hz))).mpr (sub_lt_sub_left A.xy _)

theorem upper : B.J < B.U := by
  apply sub_lt_sub_right
  by_contra! h
  have hl := A.yh.trans A.hl
  exact B.cost_gt.not_ge ((mul_lt_of_lt_one_right (B.χpos A.xy hl)
    (B.smaller A.yn)).le.trans (B.χle A.xy hl h))

theorem lower : B.J < B.W := by
  apply sub_lt_sub_right
  by_contra! h
  exact B.cost_gt.not_ge ((mul_lt_of_lt_one_left (B.χpos A.xy A.yn)
    (B.smaller (A.yh.trans A.hl))).le.trans (B.χle A.xy A.yn h))

theorem jl' : B.J < B.Λ := by
  have h : B.J^2 < B.Λ^2 := by
    rw [B.sqla,sq]
    exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg B.upper B.lower.le B.jp B.up.le
  nlinarith only [h,B.lap]

end Model

end
end SPR.N8.Stack
