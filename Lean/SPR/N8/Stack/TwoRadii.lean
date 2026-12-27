import SPR.N8.Stack.Radius
import SPR.N8.Stack.Chord

/-!
# Comparison with two real points without choosing complex roots
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

def last (_ : Model A) := max A.j A.N
def rad := Real.sqrt (B.R.val A.d)
def top := max B.last (A.d+B.rad)

theorem hl : A.h < B.last := A.hj.trans_le (le_max_left _ _)
theorem lw : B.last < B.w := max_lt B.jw B.Nw
theorem jl : A.j ≤ B.last := le_max_left _ _
theorem nl : A.N ≤ B.last := le_max_right _ _
theorem lt' : B.last ≤ B.top := le_max_left _ _
theorem rt : A.d + B.rad ≤ B.top := le_max_right _ _
theorem sqrad : B.rad ^ 2 = B.R.val A.d := Real.sq_sqrt (B.R.nn A.dp.le)
theorem rp : 0 < B.rad := Real.sqrt_pos.mpr (B.pos B.hm le_rfl)

theorem real_point {z : ℝ} (hz : A.y < z) (hr : z = A.d + B.rad) :
    B.χ A.y z ^ 2 ≤ B.lateR A.y := by
  have hp := B.R.lower (A.bp.trans B.hm).le A.d
  have hm : B.R.m ≤ z := by
    rw [hr]
    nlinarith only [B.sqrad,hp,B.rp]
  have he (u : ℝ) : B.R.val u = (z-u)^2+2*(z-B.R.m)*(u-A.d) := by
    have h : (z-A.d)^2 = B.R.val A.d := by rw [hr,add_sub_cancel_left,B.sqrad]
    linarith only [h,B.R.delta A.d u]
  rw [χ,lateR,div_pow,div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr (A.xy.trans hz))) B.px.2,
    he A.x,he A.y]
  have hv := mul_le_mul (sub_le_sub_left A.xy.le z) (sub_le_sub_left A.xy.le z)
    (sub_pos.mpr hz).le (sub_pos.mpr (A.xy.trans hz)).le
  have hh := mul_le_mul (sub_le_sub_right A.xy.le A.d) hv (mul_self_nonneg _)
    (sub_pos.mpr (A.dx.trans A.xy)).le
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hm)]

theorem last_point : B.χ A.h B.last ^ 2 ≤ B.lateR A.h := by
  let r := Real.sqrt (B.R.val A.h)
  have h₀ := B.R.lower (A.bp.trans B.hm).le A.h
  have hr : r^2 = B.R.val A.h := Real.sq_sqrt (B.R.nn (A.xp.trans (A.xy.trans A.yh)).le)
  have hm : B.R.m-A.h ≤ r := by
    nlinarith only [hr,h₀,show 0 ≤ r from Real.sqrt_nonneg _]
  have hh : B.last-A.h < r := by
    nlinarith only [hr,B.radius,B.lw,B.hw,show 0 ≤ r from Real.sqrt_nonneg _]
  have hx := sub_pos.mpr (A.xy.trans A.yh)
  have hu : B.R.val A.x ≤ (r+(A.h-A.x))^2 := by
    linarith only [B.R.delta A.x A.h,hr,mul_le_mul_of_nonneg_right hm hx.le]
  have hv := sub_pos.mpr B.hl
  have hz : (B.last-A.h)*(r+(A.h-A.x)) ≤ r*(B.last-A.x) := by
    linarith only [mul_pos hx (sub_pos.mpr hh)]
  rw [χ,lateR,div_pow,div_le_div_iff₀ (sq_pos_of_pos
    (sub_pos.mpr ((A.xy.trans A.yh).trans B.hl))) B.px.2,← hr]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
  rw [← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (mul_pos hv (add_pos (hv.trans hh) hx)).le hz 2

end Model

end
end SPR.N8.Stack
