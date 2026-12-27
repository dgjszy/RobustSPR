import Mathlib.Tactic

/-!
# The reduced four-parameter comparison

The auxiliary values p and q are kept as coordinates to make the
identities from the physical distances explicit. The height e measures
a possible excess of the late centre in the first spectrum.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

/-- Common domain of the two comparisons. -/
structure Region where
  x : ℝ
  s : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  e : ℝ
  q : ℝ
  p : ℝ
  xp : 0 < x
  xl : x < 1
  sp : 0 < s
  sl : s < 1
  up : 0 < u
  ul : u ≤ 6
  qp : 0 < q
  pp : 0 < p
  pv : p < v
  vl : v+q < 1
  eq : q = x^2/(1+u)
  ep : p = u*q
  small : 8*q*s < 1
  area : s*(q+u*v) < 1
  wide : s*(1+p+2*x) < w
  limit : w ≤ u*v/(1+p)
  en : 0 ≤ e
  first : u < 1+x^2*(2/(v+q)+4/(1+v+q)+5*s/(1-2*s*q))
  deeper : 0 < e →
    let a := u*v/(1+p)
    w ≤ a/(1+s*x^2/((1+p)*(a-s*(1+p)))) ∧
      e ≤ 2*(w-s*(1+p))/5 ∧
      u < 1+x^2*(2/(v+q)+4*s/(1-2*s*q)+1/(1+2*e/s)-s/(w+s*q))

namespace Region

variable (R : Region)

def d := 1+R.s-2*R.s*R.q
def excess := R.w-R.s*(1-R.q)
def price :=
  R.s * max 0 (2 - (R.x ^ 2 + R.p + R.v)) +
    (1 - R.x ^ 2) * R.s ^ 2 * R.excess ^ 2 * (5 / R.d ^ 3 + R.w / R.d ^ 4) / 2

theorem vp : 0 < R.v := R.pp.trans R.pv
theorem ql : R.q < 1 := by linarith only [R.vl,R.vp]
theorem vl' : R.v < 1 := by linarith only [R.vl,R.qp]
theorem one : 0 < 1 + R.p := add_pos one_pos R.pp
theorem wp : 0 < R.w :=
  (mul_pos R.sp (add_pos R.one (by have := R.xp; positivity))).trans R.wide
theorem gap : R.s * (1 + R.p) < R.w :=
  lt_trans (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (by have := R.xp; positivity)) R.sp)
    R.wide
theorem sw : R.s < R.w := by
  linarith only [R.gap,mul_pos R.sp R.pp]
theorem low : 3 / 4 < 1 - 2 * R.s * R.q := by linarith only [R.small]
theorem bottom : 3 / 4 + R.s < R.d := by unfold d; linarith only [R.low]
theorem dp : 0 < R.d := by linarith only [R.sp,R.bottom]
theorem np : 0 < 1 - 2 * R.s * R.q := by linarith only [R.low]
theorem wide' : R.s * (1 - R.q) < R.w := by
  linarith only [R.sw,mul_pos R.sp R.qp]
theorem excess_pos : 0 < R.excess := sub_pos.mpr R.wide'
theorem p_eq : R.p = (1 - 1 / (1 + R.u)) * R.x ^ 2 := by
  rw [R.ep,R.eq]
  have := R.up
  field_simp
  ring
theorem sum : R.p + R.q = R.x ^ 2 := by
  rw [R.ep,R.eq]
  have := R.up
  field_simp
  ring

end Region

end
end SPR.N8.Twin
