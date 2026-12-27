import SPR.N8.Twin.Parameters

/-!
# Estimates uniform at the open face ξ = 0
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

namespace Region

variable (R : Region)

theorem ceiling : R.w ≤ R.v + 11 * R.x ^ 2 := by
  have hp := R.vp
  have ha : 2/(R.v+R.q)*R.v ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos hp R.qp)]
    linarith only [R.qp]
  have hb : 4/(1+R.v+R.q)*R.v ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos (add_pos one_pos hp) R.qp)]
    linarith only [R.qp,R.vl']
  have hc : 5*R.s/(1-2*R.s*R.q)*R.v ≤ 20/3 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ R.np]
    linarith only [R.low,mul_lt_mul_of_pos_right R.sl hp,R.vl']
  have hd : (2/(R.v+R.q)+4/(1+R.v+R.q)+5*R.s/(1-2*R.s*R.q))*R.v ≤ 11 := by
    linarith only [ha,hb,hc]
  linarith only [(le_div_iff₀ R.one).mp R.limit,mul_pos R.wp R.pp,
    mul_lt_mul_of_pos_right R.first hp,mul_le_mul_of_nonneg_left hd (sq_nonneg R.x)]

theorem near : 2 * R.s * R.x - 11 * R.x ^ 2 ≤ R.v - R.s := by
  linarith only [R.ceiling,R.wide,mul_pos R.sp R.pp]

theorem extra : R.e ≤ 2 / 5 * (R.v - R.s + 11 * R.x ^ 2) := by
  rcases R.en.eq_or_lt with he|he
  · linarith only [he,R.ceiling,R.sw]
  · linarith only [(R.deeper he).2.1,R.ceiling,mul_pos R.sp R.pp]

variable (hx : R.x ≤ 1 / 32)
include hx

theorem slope : R.x ^ 2 ≤ R.x / 32 := by
  linarith only [mul_le_mul_of_nonneg_right hx R.xp.le]

theorem room : 3 * R.x / 2 ≤ 1 - R.s := by
  by_contra! h
  linarith only [R.near,h,mul_lt_mul_of_pos_right h R.xp,R.vl',R.slope hx,R.xp]

theorem small_excess : R.excess ≤ 5 / 4 * (1 - R.s) := by
  unfold excess
  linarith only [R.ceiling,R.room hx,R.slope hx,R.vl,R.qp,R.sum,R.pp,
    mul_lt_mul_of_pos_right R.sl R.qp]

theorem strong : 15 * R.s ^ 2 ≤ R.d ^ 4 := by
  have hc : 127/128*(1+R.s) ≤ R.d := by
    unfold d
    linarith only [R.sum,R.pp,mul_lt_mul_of_pos_right R.sl R.qp,R.slope hx,hx,R.sp]
  have hs := R.sp
  have ht := pow_le_pow_left₀ (by positivity) hc 4
  have hh : 4*R.s ≤ (1+R.s)^2 := by linarith only [sq_nonneg (1-R.s)]
  linarith only [ht,pow_le_pow_left₀ (by positivity) hh 2,sq_nonneg R.s]

theorem small_cost :
    (1 - R.x ^ 2) * R.s ^ 2 * R.excess ^ 2 * (5 / R.d ^ 3 + R.w / R.d ^ 4) / 2 ≤
      75 / 128 * (1 - R.s) ^ 2 := by
  have hd := R.dp
  have hw := R.wp
  have ha : 5*R.d+R.w ≤ 45/4 := by
    unfold d
    linarith only [R.ceiling,R.sl,R.vl',R.slope hx,hx,mul_pos R.sp R.qp]
  have hb : (1-R.x^2)*R.s^2*(5/R.d^3+R.w/R.d^4) ≤ 3/4 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg R.s),R.strong hx,
      mul_nonneg (mul_nonneg (sq_nonneg R.x) (sq_nonneg R.s))
        (show 0 ≤ 5*R.d+R.w by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg R.excess),
    pow_le_pow_left₀ R.excess_pos.le (R.small_excess hx) 2]

end Region

end
end SPR.N8.Twin
