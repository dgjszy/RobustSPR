import SPR.N8.Stack.FrameBasic
import SPR.N8.Stack.Lengths

/-!
# The endpoint ceiling, before division by the remaining distance
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

def tailCost := B.frame.z*B.frame.g
def margin := 1-B.frame.z*B.t
def Ξ := B.tailCost/B.margin

theorem mp' : 0 < B.margin := by
  have ht := B.th
  have hy := B.frame.yt
  rw [margin]
  exact sub_pos.mpr ((mul_lt_mul_of_pos_left ht B.frame.zp).trans (B.zy.trans_lt hy))

theorem margin_eq : B.χ A.y B.top = B.margin := by
  rw [B.ex,χ',margin,B.fz,B.lag]
  have hx := sub_pos.mpr B.xj'
  field_simp
  ring

theorem lp : B.frame.p * B.frame.z < B.X / (B.Λ - B.X) := by
  refine lt_of_eq_of_lt ?_ B.key
  rw [Scale.p,B.fz]
  change B.k/(1+(1-B.k)*(B.X/(B.J-B.X)))*(B.X/(B.J-B.X)) = _
  have hx := sub_pos.mpr B.xj'
  have hu := sub_pos.mpr ((mul_lt_of_lt_one_left B.Xp B.kt).trans B.xj')
  have hv := B.Xp
  have hh := sub_pos.mpr B.kt
  field_simp
  ring

theorem cost_small : B.cost < (1 - B.frame.p * B.frame.z * B.t) ^ 2 := by
  have hp : 0 < B.χ' B.Λ := div_pos (sub_pos.mpr B.yl) (sub_pos.mpr B.xl)
  refine B.mean.trans_lt (pow_lt_pow_left₀ ?_ hp.le (by decide : 2 ≠ 0))
  have he : B.χ' B.Λ = 1-B.X/(B.Λ-B.X)*B.t := by
    rw [χ',div_mul_eq_mul_div,show B.X*B.t = B.Y-B.X by rw [B.xt]; unfold Y X; ring]
    have h := sub_pos.mpr B.xl
    field_simp
    ring
  rw [he]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right B.lp B.tp) _

theorem cap : B.cost < B.margin + B.t * B.tailCost := by
  apply B.cost_small.trans_le
  have he := mul_lt_mul_of_pos_left B.th B.frame.zp
  rw [B.zy] at he
  unfold margin tailCost
  rw [Scale.g]
  linarith only [mul_nonneg (sub_pos.mpr he).le
    (mul_nonneg (mul_pos B.frame.zp B.tp).le (sq_nonneg B.frame.p))]

theorem cap' : B.cost < B.margin * (1 + B.t * B.Ξ) := by
  rw [Ξ,mul_add,mul_one,← mul_assoc,mul_comm B.margin B.t,mul_assoc,
    mul_div_cancel₀ _ B.mp'.ne']
  exact B.cap

theorem money : 0 < B.tailCost := by
  have hv := B.cost_gt
  rw [B.margin_eq] at hv
  exact pos_of_mul_pos_right (by linarith only [hv,B.cap] : 0 < B.t*B.tailCost) B.tp.le

theorem gp : 0 < B.frame.g := pos_of_mul_pos_right B.money B.frame.zp.le
theorem Ξp : 0 < B.Ξ := div_pos B.money B.mp'

end Model

end
end SPR.N8.Stack
