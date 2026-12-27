import SPR.N9.FreeRate.Parameter

/-!
# Covariance of the full pair under a change of frequency unit
-/

noncomputable section
namespace SPR.N9.FreeRate

variable {c : ℝ}

theorem den_scale (c k n K T : ℝ) :
    den (c * k) (c * n) (c * K) (c * T) = c^2 * den k n K T := by
  unfold den
  ring

theorem space_scale (hc : 0 < c) (k n K T : ℝ) :
    space (c * k) (c * n) (c * K) (c * T) = c * space k n K T := by
  rw [space, space,den_scale,← mul_div_assoc,
    show c * K * (c * k) * (c * k + c * T) = c^2 * (c * (K * k * (k + T))) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')

namespace Pair
variable (B : Pair)

/-- Use the same factor for all distances, including the two early roots. -/
def scale (hc : 0 < c) : Pair where
  k := c * B.k
  n := c * B.n
  K := c * B.K
  s := c * B.s
  τ := c * B.τ
  r := c * B.r
  q := c^2 * B.q
  θ := B.θ
  N := c * B.N
  kp := mul_pos hc B.kp
  kn := mul_lt_mul_of_pos_left B.kn hc
  Kp := mul_pos hc B.Kp
  Kk := mul_lt_mul_of_pos_left B.Kk hc
  sp := mul_nonneg hc.le B.sp
  st := mul_lt_mul_of_pos_left B.st hc
  rp := mul_pos hc B.rp
  rK := mul_lt_mul_of_pos_left B.rK hc
  qp := mul_pos (pow_pos hc 2) B.qp
  top := B.top
  bottom := by
    convert mul_le_mul_of_nonneg_left B.bottom hc.le using 1 <;> ring
  space_pay := by
    rw [← mul_add,← mul_add,← mul_sub,space_scale hc]
    exact mul_le_mul_of_nonneg_left B.space_pay hc.le
  product_pay := by
    rw [← mul_add,← mul_add,← mul_sub c B.τ B.s,den_scale]
    have hd := den_pos (add_pos_of_pos_of_nonneg B.kp B.sp)
      (add_pos_of_pos_of_nonneg B.np B.sp) B.Kp (sub_nonneg.mpr B.st.le)
    rw [le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left ((le_div_iff₀ hd).mp B.product_pay)
      (show 0 ≤ c^4 by positivity) using 1 <;> ring
  second := by
    convert mul_le_mul_of_nonneg_left B.second (sq_nonneg c) using 1 <;> ring
  early := by
    convert mul_le_mul_of_nonneg_left B.early hc.le using 1 <;> ring
  sum := by
    convert mul_le_mul_of_nonneg_left B.sum (sq_nonneg c) using 1 <;> ring

theorem rate_scale (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    (B.scale hc).rate (c * t) = c * B.rate t := by
  have hs := B.sp
  have hp := B.tp
  have hh : (B.scale hc).charge (c * t) = B.charge t := by
    dsimp only [charge, scale]
    rw [← mul_add c t B.τ,← mul_add c t B.s]
    field_simp
  rw [rate,hh,rate,← mul_div_assoc]
  dsimp only [scale]
  ring

end Pair

end SPR.N9.FreeRate
end
