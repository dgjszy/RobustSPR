import SPR.N9.Opposed.Panel
import SPR.N9.Opposed.Floor

/-!
# Only two ordinary width coefficients enter the cubic budget
-/

namespace SPR.N9.Opposed

noncomputable section


open Real

namespace Window

variable (h : Window)


open Scalar

theorem second_low (m : Weights) :
    level h.N h.b h.x + h.k^2 + h.Z^2 + 4*h.n*h.W ≤ h.s₂ m := by
  have hp := m.sq_floor h.tp (h.TA.trans h.one)
  have hy := pow_lt_pow_left₀ h.AC h.Ap.le (by decide : 2 ≠ 0)
  have hv := pow_lt_pow_left₀ h.lT h.lp.le (by decide : 2 ≠ 0)
  unfold s₂ level x N
  linarith only [hp,hy,hv,pow_le_one₀ h.Ap.le h.one.le (n := 2)]

theorem third_high (m : Weights) :
    h.s₃ m ≤ (2*h.N+h.x)^3-2*h.N^3-2*h.b^3+31/2+h.k^3+h.Z^3+6*h.n*h.W*h.N := by
  have hp := m.cube_floor h.tp (h.TA.trans h.one)
  have hy := pow_lt_pow_left₀ h.AC h.Ap.le (by decide : 3 ≠ 0)
  have hv := pow_lt_pow_left₀ h.lT h.lp.le (by decide : 3 ≠ 0)
  unfold s₃ x N
  linarith only [hp,hy,hv,pow_le_one₀ h.Ap.le h.one.le (n := 3)]

theorem target {e : Ends h} {w : Weights} (J : e.Data w) :
    rate h.N h.b h.d < 3*(h.cut-h.s₁) := by
  unfold rate cut s₁ N d
  linarith only [J.ranges.2]

theorem sign {e : Ends h} {w : Weights} (J : e.Data w) (m : Weights)
    (hm : h.m ≤ 4) (positive : 0 ≤ h.s₂ m) :
    (h.s₁-h.cut)*3*h.s₂ m+2*h.s₃ m < 0 := by
  have hr : 0 < rate h.N h.b h.d := by linarith only [J.N6,J.above]
  have hg := J.panel hm
  unfold raw at hg
  have ha := mul_pos (sub_pos.mpr h.kb) (sq_pos_of_pos h.kp)
  have hb := mul_pos (sub_pos.mpr (h.Zp.trans h.pb)) (sq_pos_of_pos h.zp)
  have hc := mul_pos (mul_pos h.np h.wp) (sub_pos.mpr J.above)
  linarith only [hg,ha,hb,hc,mul_le_mul_of_nonneg_right (h.target J).le positive,
    mul_le_mul_of_nonneg_left (h.second_low m) hr.le,h.third_high m]

end Window

end
end SPR.N9.Opposed

