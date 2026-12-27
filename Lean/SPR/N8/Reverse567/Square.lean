import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# A two-pole extremum with a prescribed intermediate distance

Eliminate the two free positions P and Q using z=PQ/D. The bound
is strict because they lie on opposite sides of D.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

/-- Two positive masses and strictly separated pole distances. -/
structure Square where
  A : ℝ
  B : ℝ
  g : ℝ
  L : ℝ
  P : ℝ
  D : ℝ
  Q : ℝ
  ap : 0 < A
  bp : 0 < B
  gp : 0 < g
  pp : 0 < P
  pd : P < D
  dq : D < Q
  ql : Q < L

namespace Square

variable (S : Square)

def z := S.P*S.Q/S.D
def I := S.A*S.D*S.L/(S.D+S.g)
def J := S.B*S.D*S.g/(S.L-S.D)
def total := S.A*S.P*S.Q/((S.P+S.g)*(S.Q+S.g)) -
  S.B * S.P * S.Q / ((S.L - S.P) * (S.L - S.Q))
def bound := S.I*S.z/(S.L*(S.z+S.g)) - S.J*S.z/(S.g*(S.L-S.z))

theorem dp : 0 < S.D := S.pp.trans S.pd
theorem qp : 0 < S.Q := S.dp.trans S.dq
theorem lp : 0 < S.L := S.qp.trans S.ql
theorem dl : S.D < S.L := S.dq.trans S.ql
theorem pl : S.P < S.L := S.pd.trans S.dl
theorem zp : 0 < S.z := div_pos (mul_pos S.pp S.qp) S.dp
theorem ip : 0 < S.I := div_pos (mul_pos (mul_pos S.ap S.dp) S.lp) (add_pos S.dp S.gp)
theorem jp : 0 < S.J := div_pos (mul_pos (mul_pos S.bp S.dp) S.gp) (sub_pos.mpr S.dl)

theorem zl : S.z < S.L := by
  rw [z,div_lt_iff₀ S.dp]
  exact (mul_lt_mul_of_pos S.pd S.ql S.pp S.lp).trans_eq (mul_comm _ _)

theorem product : S.z * S.D = S.P * S.Q := div_mul_cancel₀ _ S.dp.ne'

theorem left :
    S.A * S.P * S.Q / ((S.P + S.g) * (S.Q + S.g)) < S.I * S.z / (S.L * (S.z + S.g)) := by
  have he : (S.D+S.g)*(S.z+S.g) < (S.P+S.g)*(S.Q+S.g) := by
    have ht : S.D+S.z < S.P+S.Q := by
      apply lt_of_mul_lt_mul_left _ S.dp.le
      linarith only [S.product,mul_pos (sub_pos.mpr S.pd) (sub_pos.mpr S.dq)]
    linarith only [S.product,mul_lt_mul_of_pos_right ht S.gp]
  refine (div_lt_div_of_pos_left (mul_pos (mul_pos S.ap S.pp) S.qp)
    (mul_pos (add_pos S.dp S.gp) (add_pos S.zp S.gp)) he).trans_eq ?_
  have hl := S.lp
  rw [I,mul_assoc S.A S.P,← S.product]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem right :
    S.J * S.z / (S.g * (S.L - S.z)) < S.B * S.P * S.Q / ((S.L - S.P) * (S.L - S.Q)) := by
  have he : (S.L-S.P)*(S.L-S.Q) < (S.L-S.D)*(S.L-S.z) := by
    have ht : S.D+S.z < S.P+S.Q := by
      apply lt_of_mul_lt_mul_left _ S.dp.le
      linarith only [S.product,mul_pos (sub_pos.mpr S.pd) (sub_pos.mpr S.dq)]
    linarith only [S.product,mul_lt_mul_of_pos_right ht S.lp]
  refine lt_of_eq_of_lt ?_ (div_lt_div_of_pos_left (mul_pos (mul_pos S.bp S.pp) S.qp)
    (mul_pos (sub_pos.mpr S.pl) (sub_pos.mpr S.ql)) he)
  have hg := S.gp
  rw [J,mul_assoc S.B S.P,← S.product]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem strict : S.total < S.bound := sub_lt_sub S.left S.right

end Square

end
end SPR.N8.Reverse567
