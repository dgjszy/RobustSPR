import SPR.N8.Vertical.Gain
import SPR.N8.Vertical.Eighth

/-!
# The two factors charged in the same left-window estimate
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame quadAt product_less)
open Projection

namespace Full

variable (F : Full)

def δ := max 0 (F.O+F.m-(F.A+F.B))

theorem δp : 0 ≤ F.δ := le_max_left _ _

theorem δo : F.δ ≤ F.O :=
  max_le F.OP.le (by linarith only [F.mb,F.AP])

theorem δbound :
    2*F.O*F.δ ≤ (F.O-F.C.e)*(1+F.U+F.O+F.δ) := by
  rcases max_choice (0:ℝ) (F.O+F.m-(F.A+F.B)) with h|h
  · unfold δ
    rw [h,mul_zero]
    have h₁ := F.OP
    have h₂ := F.U_pos
    have h₃ := sub_pos.mpr F.hard
    positivity
  · unfold δ
    rw [h]
    linarith only [F.gap,F.mid,mul_pos (sub_pos.mpr F.hard) F.mp]

theorem together {x y : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) :
    (1+F.m*x)*(1+(F.O-F.δ)*y) ≤ (1+F.I*y)*(1+F.P*x) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr (F.mb.trans F.bp').le) (sub_nonneg.mpr hx)
  have h₂ := mul_nonneg (sub_nonneg.mpr
    (show F.O+F.m-(F.A+F.B) ≤ F.δ from le_max_right _ _)) hy
  have h₃ := mul_lt_mul F.ai F.bp'.le F.bp F.IP.le
  have h₄ : (F.O-F.δ)*F.m ≤ F.I*F.P := by
    linarith only [F.mid,h₃,mul_nonneg F.δp F.mp.le]
  linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr F.ai.le) hy,
    mul_nonneg (sub_nonneg.mpr F.bp'.le) hy,
    mul_le_mul_of_nonneg_right h₄ (mul_nonneg hy (hy.trans hx))]

def j := min F.a F.η

theorem ju : F.u ≤ F.j := by
  apply le_min F.ua.le
  apply le_of_mul_le_mul_left _ F.ap
  rw [F.center,mul_comm F.a]
  exact mul_le_mul_of_nonneg_left F.av.le F.up.le

theorem joint {l : ℝ} (hl : 0 ≤ l) (ht : l ≤ 1) :
    (1+F.m*F.x)*(1+F.C.e*(F.x*l))^2 ≤
      (1+(F.x+F.j)*l/8)*((1+F.I*(F.x*l))*(1+F.P*F.x)*(1+F.O*(F.x*l))) := by
  have hy := mul_nonneg F.xp.le hl
  have hs := F.U_pos
  have ho := F.OP
  have hm := F.mp
  have hg := F.xp
  have hh := eighth (show 0 < 1+F.U by positivity) F.δp F.δo F.C.ep hy F.δbound
  have hx : F.U*F.x = F.u := by
    have := F.sp
    have := F.kp
    unfold Data.U Scale.x
    field_simp
  have h₁ : 1+(1+F.U)*(F.x*l)/8 ≤ 1+(F.x+F.j)*l/8 := by
    linarith only [mul_le_mul_of_nonneg_right F.ju hl,congrArg (· * l) hx]
  have h₂ := mul_le_mul h₁ (F.together hy (mul_le_of_le_one_right hg.le ht))
    (by have := sub_nonneg.mpr F.δo; positivity) (by have := F.up.trans_le F.ju; positivity)
  have hv := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1+F.O*(F.x*l) by positivity)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+F.m*F.x)).trans ?_
  convert hv using 1 <;> ac_rfl

end Full

end
end SPR.N8.Vertical
