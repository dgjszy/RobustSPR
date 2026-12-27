import SPR.N8.Stack.Tail

/-!
# Relative derivatives of the factored spectrum
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord Fourth

structure Model (A : Central.Data) extends Slice A, Tail A where
  hm : A.b < R.m

namespace Model

variable {A : Central.Data} (B : Model A)

theorem hw : A.h < B.w := A.hN.trans B.Nw
theorem xw : A.x < B.w := (A.xy.trans A.yh).trans B.hw
theorem vw : A.v < B.w := A.vx.trans B.xw
theorem wp : 0 < B.w := A.xp.trans B.xw
theorem xg : A.x < B.G := (A.xy.trans A.yh).trans B.hG
theorem xj : A.x < A.j := (A.xy.trans A.yh).trans A.hj
theorem xp : 0 < A.x - A.d := sub_pos.mpr A.dx
theorem cx : A.c < A.x := A.ca.trans (A.ab.trans A.bx)
theorem ux : A.u < A.x := A.uv.trans A.vx

theorem swp : 0 < A.S.eval B.w := by
  have ht : four A.toLayout B.w < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr (A.rs.trans (A.sx.trans B.xw)))
      (sub_neg.mpr (A.sx.trans B.xw))) (sub_neg.mpr B.hw)) (sub_pos.mpr B.wl)
  linarith only [B.sw,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg B.pp ht) (B.ew.pos _ B.wp)]

theorem slope_cap : Middle.slope B.E B.w ≤ 4 / B.w := by
  rw [Middle.slope,div_le_div_iff₀ (B.ew.pos _ B.wp) B.wp]
  have hd := B.ew.degree
  have hd' := B.E.natDegree_derivative_le
  rw [eval_eq_sum_range' (show B.E.derivative.natDegree < 4 by omega),
    eval_eq_sum_range' (show B.E.natDegree < 5 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  have hb := B.wp
  have hp := B.ew.coeff
  linarith only [hp 0,mul_nonneg (hp 1) hb.le,mul_nonneg (hp 2) (sq_nonneg B.w),
    mul_nonneg (hp 3) (pow_nonneg hb.le 3)]

theorem rate {t : ℝ} (ht : A.v < t) (hs : 0 < A.S.eval t) :
    Rate t (fun z => A.S.eval z)
      (0 + B.L.rate t + B.R.rate t + 2 * (1 / (t - A.v)) + 2 * (1 / (t - A.u))) := by
  obtain ⟨h₁,h₂⟩ := B.both ((A.up.trans A.uv).trans ht) hs
  simp_rw [B.sheet]
  exact ((((Rate.constant _).mul (Vertical.Sheets.pair_rate h₁)).mul
    (Vertical.Sheets.pair_rate h₂)).mul (Rate.linear ht.ne').square).mul
      (Rate.linear (A.uv.trans ht).ne').square

end Model

end
end SPR.N8.Stack
