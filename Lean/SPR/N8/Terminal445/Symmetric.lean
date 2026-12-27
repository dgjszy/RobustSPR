import SPR.N8.Terminal445.PoleTest
import SPR.N8.Terminal445.Replace
import SPR.N8.Cap445.Original

/-!
# The symmetric coordinates of the two actual odd poles
-/

namespace SPR.N8.Terminal445

noncomputable section

open Polynomial Five Middle Fourth

open Scale44 Shared44 Projection445

namespace Trace

variable {P : Profile} (T : Trace P)

def s := (T.a + T.b) / 2
def t := T.a * T.b

theorem sp : 0 < T.s := div_pos (add_pos T.ap T.bp) (by norm_num)
theorem tp : 0 < T.t := mul_pos T.ap T.bp
theorem ds : T.D ≤ T.s := by
  unfold s
  linarith only [T.DB, T.Bb, T.bA, T.Aa]

theorem bounds : Cap445.Box T.z T.s T.t T.D T.l := by
  refine ⟨T.zp.le, T.z1, T.sp.le, T.tp.le, ?_, T.Dp.le, T.ds, T.lp, T.l1.le⟩
  unfold t s
  linarith only [sq_nonneg (T.a - T.b)]

theorem grow (r : ℝ) (hr : T.D ≤ r) :
    (r + T.σ) * (T.t - 2*r*T.s + r^2) ≤ (1+r)^3 := by
  rw [show T.t - 2*r*T.s + r^2 = (T.a-r)*(T.b-r) by unfold t s; ring, ← mul_assoc]
  exact (T.cubic hr).le

theorem positive : (P.G.i-P.G.w) *
    (P.G.K/(1+P.G.w*P.G.K)+P.G.N/(1+P.G.w*P.G.N)) < 1 := by
  have hu := P.early.toll
  have hh := P.G.rate_gt.trans_le P.G.rate_mono
  have hp := mul_pos (mul_pos (sub_pos.mpr P.G.wi) (sub_pos.mpr (P.G.cb.trans P.G.ba)))
    (mul_pos (div_pos P.G.wp P.G.ap) (zero_lt_one.trans hh))
  have hq := mul_pos (sub_pos.mpr P.G.wc) (sub_pos.mpr P.G.wa)
  exact sub_pos.mp ((div_pos hp hq).trans hu)

theorem eval_w :
    (P.G.i-P.G.w) * T.v * T.t < 1+P.G.i*T.v := by
  have hn : (1 + P.G.K * P.G.w) * (1 + P.G.N * P.G.w) ≥ 1 :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (mul_pos P.G.Kp P.G.wp).le)
      (le_add_of_nonneg_right (mul_pos P.G.Np P.G.wp).le)
  have he : (P.G.i-P.G.w)/P.G.i ≤ low P.G (-P.G.w) := by
    simp only [low, mul_neg, sub_neg_eq_add, neg_div, ← sub_eq_add_neg]
    rw [sub_div, div_self P.G.ip.ne']
    exact le_mul_of_one_le_left
      (sub_nonneg.mpr ((div_le_one P.G.ip).mpr P.G.wi.le)) hn
  have hv := T.vp
  have hi := P.G.ip
  have hx := sub_pos.mpr T.vK
  have hy := sub_pos.mpr T.vN
  have hh := he.trans_lt T.atW
  unfold low at hh
  unfold t a b pole
  field_simp at hh ⊢
  linarith only [hh]

end Trace

end
end SPR.N8.Terminal445
