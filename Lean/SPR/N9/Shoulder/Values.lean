import SPR.N9.Shoulder.Actual
import SPR.N9.Origin.Actual
import SPR.N8.Stack.Peaks

/-!
# Translating the weak factors without losing their leading amplitudes
-/

namespace SPR.N9.Shoulder

noncomputable section


open Polynomial Shift Origin SPR.N8 SPR.N8.Stack

variable (B : Block)

theorem lo_mul (t : ℝ) :
    (B.D.P false).eval (t + B.ε) = -((B.D.P false).coeff 3) * third B.shape t := by
  conv_lhs => rw [B.valid.lo_factor]
  simp only [eval_mul,eval_C,eval_sub,eval_X]
  have he (z : ℝ) : t + B.ε - z = -(z - B.ε - t) := by ring
  simp only [he,mul_neg,neg_mul,neg_neg]
  rfl

theorem lo_pos : 0 < (B.D.P false).coeff 3 := by
  have ht : (B.D.P false).eval B.x < 0 := B.late.sign false
  have hh := lo_mul B (B.x - B.ε)
  rw [sub_add_cancel] at hh
  rw [hh,neg_mul,neg_lt_zero] at ht
  have ha := B.shape.ca.trans (B.shape.ab.trans B.shape.bx)
  have hb := B.shape.xy.trans (B.shape.yh.trans B.shape.hj)
  have hc : 0 < third B.shape (B.x - B.ε) := mul_pos
    (mul_pos_of_neg_of_neg (sub_neg.mpr ha) (sub_neg.mpr B.shape.dx)) (sub_pos.mpr hb)
  exact pos_of_mul_pos_left ht hc.le

theorem hi_mul (t : ℝ) : B.P.eval (t + B.ε) = B.P.coeff 4 * four B.shape t := by
  rw [Block.P,B.valid.hi_eval]
  have he (z : ℝ) : t + B.ε - z = -(z - B.ε - t) := by ring
  simp only [he,mul_neg,neg_mul,neg_neg]
  rfl

theorem below (t : ℝ) :
    (taylor B.ε B.S).eval t =
      (B.D.Q true false).eval (t + B.ε)+
        ((B.D.P false).coeff 3 * third B.shape t) * (taylor B.ε B.W).eval t := by
  simp only [taylor_eval,Block.S,Block.W,Data.Q,Data.W,eval_add,eval_mul,eval_sub]
  rw [lo_mul]
  ring

theorem above (t : ℝ) :
    (taylor B.ε B.S).eval t + B.P.coeff 4 * four B.shape t * (taylor B.ε B.E).eval t =
      (B.D.Q false true).eval (t + B.ε) := by
  rw [← hi_mul]
  simp only [taylor_eval,Block.S,Block.P,Block.E,Data.Q,Data.W,eval_add,eval_mul,eval_sub]
  ring

theorem peaks : TrueCuts.Cuts B.shape (B.i' - B.ε) (B.k' - B.ε) := by
  have hp := B.i'b.trans B.raw.bu
  have hg : B.k' < B.N' := B.valid.bands true true false true 2 3 (by decide)
  have ht : B.ε < B.i' := B.eα.trans (B.valid.bands true false true true 0 1 (by decide))
  have he (t : ℝ) : B.F.coeff 4 * TrueCuts.value B.shape t + (taylor B.ε B.E).eval t =
      (B.D.A true true).eval (t + B.ε) := by
    have hl : B.F.coeff 4 * TrueCuts.value B.shape t = B.F.eval (t + B.ε) := by
      rw [Block.F,B.valid.edge_eval]
      have hu (z : ℝ) : t + B.ε - z = -(z - B.ε - t) := by ring
      simp only [hu,mul_neg,neg_mul,neg_neg]
      rfl
    rw [hl,taylor_eval,Block.F,Block.E,Data.W,eval_sub]
    ring
  refine TrueCuts.of_width (sub_pos.mpr ht) (sub_lt_sub_right hp _)
    (sub_lt_sub_right B.kk' _) (sub_lt_sub_right (hg.trans (B.N'N.trans B.raw.Nn)) _)
    (B.valid.top true false) B.good ?_ ?_ ?_
  · rw [he,sub_add_cancel]
    exact B.valid.root true true 1
  · rw [he,sub_add_cancel]
    exact B.valid.root true true 2
  intro t hu hi
  rw [he]
  have hy := B.raw.iv.trans (B.raw.vx.trans (B.raw.xk.trans B.kk'))
  exact B.valid.third true true (hp.trans_le (sub_le_iff_le_add.mp hu))
    ((lt_sub_iff_add_lt.mp hi).trans hy)
end
end SPR.N9.Shoulder

