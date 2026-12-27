import SPR.N8.Slope.Scalar

/-!
# Data for eliminating the slope at v
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

/-- The unit is the distance from the interpolation zero to v.
Only two inequalities depend on the unknown common slope i. -/
structure Record where
  h : ℝ
  t : ℝ
  n : ℝ
  x : ℝ
  w : ℝ
  k : ℝ
  K : ℝ
  D : ℝ
  i : ℝ
  hp : 0 < h
  h1 : h < 1
  tp : 0 < t
  t1 : t < 1
  wp : 0 < w
  wk : w < k
  kx : k < x
  xn : x < n
  nK : n < K
  dl : 0 ≤ delta h n x
  bound : H h t w*D ≤ L h t n x w
  sum : K+k = M h n x D-i
  first : big h n x*(1-i*h+support t w i*h^2) ≤ (1+k*h)*(1+K*h)*(1-h)
  last : (n-w)*(x-w)*price t w i < w*(k-w)*(K-w)*(1+w)

namespace Record

variable (R : Record)

def cap := R.t*R.x/(2*R.t+R.x)
def top := L R.h R.t R.n R.x R.w/H R.h R.t R.w
theorem kp : 0 < R.k := R.wp.trans R.wk
theorem xp : 0 < R.x := R.kp.trans R.kx
theorem np : 0 < R.n := R.xp.trans R.xn
theorem big_pos : 0 < big R.h R.n R.x := by
  unfold big
  have := R.hp
  have := R.xp
  have := R.np
  positivity

theorem Hpos : 0 < H R.h R.t R.w := by
  have he := (mul_lt_mul_of_pos_right R.h1 R.tp).trans (by simpa using R.t1 : 1*R.t < 1)
  unfold H coeff
  linarith only [he,sq_nonneg (R.h*R.t),R.wp,
    mul_pos (show 0 < 2-R.h*R.t by linarith only [he]) R.tp,
    mul_pos (show 0 < 3-2*R.h*R.t by linarith only [he]) R.wp]

theorem top_eq : H R.h R.t R.w * R.top = L R.h R.t R.n R.x R.w :=
  mul_div_cancel₀ _ R.Hpos.ne'

theorem le_top : R.D ≤ R.top := (le_div_iff₀ R.Hpos).mpr
  ((mul_comm _ _).trans_le R.bound)

theorem capx : R.cap < R.x := by
  have h := R.tp
  have a := R.xp
  rw [cap,div_lt_iff₀ (by positivity)]
  nlinarith only [mul_pos h a,sq_pos_of_pos a]

end Record

end
end SPR.N8.Slope
