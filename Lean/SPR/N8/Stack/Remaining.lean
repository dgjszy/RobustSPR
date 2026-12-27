import SPR.N8.Stack.Cap

/-!
# Both unspent fractions on the first chord
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

theorem raw : B.gross < B.base * (1 + B.t * B.Ξ) := by
  have he := B.middle
  rw [B.margin_eq] at he
  apply lt_of_mul_lt_mul_left _ B.mp'.le
  refine he.trans (lt_of_lt_of_eq (mul_lt_mul_of_pos_left B.cap' B.bp') ?_)
  ring

theorem odd : B.χ A.y B.G < B.χ A.y A.h * (1 + B.t * B.Ξ) := by
  have ha := B.ψpos A.xy (A.iv.trans A.vx)
  have hv := B.ψpos A.xy A.vx
  have ht := B.ψle A.xy A.iv.le A.vx
  have hh := B.χpos A.xy (A.yh.trans B.hG)
  have he := ht.trans (le_mul_of_one_le_left hv.le
    (le_add_of_nonneg_right (mul_pos B.αp B.tp).le))
  apply lt_of_mul_lt_mul_left _ ha.le
  have hr := B.raw
  unfold gross base at hr
  linarith only [hr,mul_le_mul_of_nonneg_right he hh.le]

theorem even : (1 + B.α * B.t) * (1 + B.a * B.t) < (1 + B.i * B.t) * (1 + B.t * B.Ξ) := by
  have he := B.raw
  unfold gross base at he
  have hh := B.χle A.xy A.yh B.hG.le
  have hp := B.χpos A.xy A.yh
  have ha := B.ψpos A.xy A.vx
  have hv := mul_le_mul_of_nonneg_left hh (mul_pos (add_pos one_pos
    (mul_pos B.αp B.tp)) ha).le
  have hi := hv.trans_lt he
  have ha' : B.ψ A.y A.v = 1+B.a*B.t := B.ψeq A.vx B.xt
  have hi' : B.ψ A.y A.i = 1+B.i*B.t := B.ψeq (A.iv.trans A.vx) B.xt
  rw [ha',hi',mul_right_comm (1+B.i*B.t)] at hi
  exact lt_of_mul_lt_mul_right hi hp.le

theorem left_over : B.α < B.Ξ := by
  have hi := add_pos one_pos (mul_pos B.ip B.tp)
  have he := mul_lt_mul_of_pos_left
    (add_lt_add_right (mul_lt_mul_of_pos_right B.ia B.tp) 1)
    (add_pos one_pos (mul_pos B.αp B.tp))
  have hv := he.trans B.even
  rw [mul_comm (1+B.α*B.t)] at hv
  have ht := lt_of_mul_lt_mul_left hv hi.le
  apply lt_of_mul_lt_mul_right _ B.tp.le
  linarith only [ht]

end Model

end
end SPR.N8.Stack
