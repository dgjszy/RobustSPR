import SPR.N9.Slant.Scalar

/-!
# The two exact affine tests and the Laurent allowance
-/

namespace SPR.N9.Slant

noncomputable section

open SPR.N8.Slope (big delta M cost price coeff gain late)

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
  dl : -(t) ≤ (1 - h * t) * delta h n x
  second : t * H₂ h t (w / t) * D ≤ L₂ h t (w / t) (cost h n x w) (delta h n x)
  third : H₃ h t * D ≤ L₃ h t (delta h n x)
  sum : K + k = M h n x D - i
  first : big h n x * (1 - i * h + support t w i * h ^ 2) ≤ (1 + k * h) * (1 + K * h) * (1 - h)
  last : (n - w) * (x - w) * price t w i < w * (k - w) * (K - w) * (1 + w)

namespace Record

variable (R : Record)

def cap := R.t * R.x / (2 * R.t + R.x)
def b := R.w / R.t
def f := tilt (R.w / R.cap) R.t (2 + R.x / R.t)
def den := H R.h R.t R.b R.f
def num := L R.h R.t R.b R.f R.n R.x R.w
def top := R.num / R.den

theorem kp : 0 < R.k := R.wp.trans R.wk
theorem xp : 0 < R.x := R.kp.trans R.kx
theorem np : 0 < R.n := R.xp.trans R.xn
theorem big_pos : 0 < big R.h R.n R.x := by
  unfold big
  have := R.hp
  have := R.xp
  have := R.np
  positivity

theorem capx : R.cap < R.x := by
  have h := R.tp
  have a := R.xp
  rw [cap,div_lt_iff₀ (by positivity)]
  nlinarith only [mul_pos h a,sq_pos_of_pos a]


theorem capPos : 0 < R.cap := by
  have hp := R.tp
  have hx := R.xp
  unfold cap
  positivity

theorem fp : 0 ≤ R.f := by
  have hp := R.tp
  have hx := R.xp
  have hh := sub_pos.mpr R.t1
  let u := R.w / R.cap
  have he : 0 ≤ 4 * (1 - u) ^ 2 + 3 * u * (1 - u) + (2 + R.x / R.t) * u ^ 2 := by
    linarith only [sq_nonneg (6 * u - 5),
      mul_nonneg (div_pos hx hp).le (sq_nonneg u)]
  exact add_nonneg (mul_nonneg hh.le he) (mul_nonneg hp.le (sq_nonneg _))

end Record

end
end SPR.N9.Slant

