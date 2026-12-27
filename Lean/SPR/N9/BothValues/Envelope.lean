import SPR.N9.BothValues.Compact

/-!
# Two elementary bounds from one product of four linear factors
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


/-- The optimal product with one factor paid three times. -/
private theorem four {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    256*a*b^3 ≤ 27*(a+b)^4 := by
  have hp : 0 ≤ 3*a^2+14*a*b+27*b^2 := by positivity
  linarith only [mul_nonneg (sq_nonneg (3*a-b)) hp]

def peak (m n : ℝ) := 27*(m+n)^4/(256*m^3*n)

theorem cap {x m n : ℝ} (hm : 0 < m) (hn : 0 < n) (hx : 0 < x)
    (ht : 0 < 1 - x * m) : (1-x*m)*(1+x*n)^3 ≤ peak m n := by
  rw [peak,le_div_iff₀ (by positivity)]
  have h := four (mul_pos hn ht) (mul_pos hm (add_pos one_pos (mul_pos hx hn)))
  rw [show n*(1-x*m)+m*(1+x*n) = m+n by ring] at h
  convert h using 1
  ring

/-- When the initial charge dominates the average, the tangent is an upper bound. -/
theorem tangent {x m n : ℝ} (hn : 0 < n) (hx : 0 < x) (h : n ≤ m) :
    (1-x*m)*(1+x*n)^3 ≤ 1+x*(3*n-m) := by
  have hm := sub_nonneg.mpr h
  linarith only [mul_nonneg (by positivity : 0 ≤ x^2*n*(3+3*x*n+x^2*n^2)) hm,
    show 0 < x^3*n^3*(2+x*n) by positivity]

theorem bound_slope : slopeL C < 3*meanR C := by
  by_contra! h
  have ht := tangent (mean_pos C) (jump_pos C) ((show meanR C ≤ 3*meanR C by
    linarith only [mean_pos C]).trans h)
  have he := mul_nonpos_of_nonneg_of_nonpos (jump_pos C).le (sub_nonpos.mpr h)
  have hy := add_pos one_pos (mul_pos (jump_pos C)
    (add_pos (right_pos (vY C)) (one_div_pos.mpr C.zero_v)))
  have hs := mul_lt_mul_of_pos_left (show right C.Y C.v < right C.d C.v from
    one_div_lt_one_div_of_lt (sub_pos.mpr C.vd)
      (sub_lt_sub_right (C.dx.trans (C.xk.trans C.kY)) _)) (jump_pos C)
  linarith only [compact C,hs,mul_le_mul_of_nonneg_right ht hy.le,
    mul_nonpos_of_nonpos_of_nonneg he hy.le]

def ceiling :=
  3*meanR C-slopeL C+peak (slopeL C) (meanR C)*(right C.Y C.v+1/C.v)-1/C.v

/-- The earlier of the two contact positions has disappeared. -/
theorem budget (h : meanR C ≤ slopeL C) : right C.d C.v < ceiling C := by
  have ht := tangent (mean_pos C) (jump_pos C) h
  have hp := cap (slope_pos C) (mean_pos C) (jump_pos C) (small C)
  have hy := mul_pos (jump_pos C) (add_pos (right_pos (vY C)) (one_div_pos.mpr C.zero_v))
  apply lt_of_mul_lt_mul_left _ (jump_pos C).le
  unfold ceiling
  linarith only [compact C,ht,mul_le_mul_of_nonneg_right hp hy.le]

end
end SPR.N9.BothValues
