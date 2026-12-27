import SPR.N8.Scale44.Units

/-!
# The early slope price in the common unit
-/

namespace SPR.N8.Scale44

open Polynomial

noncomputable section

namespace Distances

variable (U : Distances)

/-- Convert any late factor at an early point. -/
theorem far {x v e y : ℝ} (hx : U.R * x = U.P.s - v) (he : e * (y - U.P.s) = U.R) :
    e * (y - v) = U.R * (1 + x * e) := by
  linear_combination he - e*hx

theorem first {x v : ℝ} (hx : U.R * x = U.P.s - v) :
    U.G.Δ * (v - U.P.τ) = U.R * (1 - x * U.G.Δ) := by
  linear_combination U.δ + U.G.Δ*hx

theorem shift {x v : ℝ} (hx : U.R * x = U.P.s - v) :
    U.R * (U.G.s - x) = v := by
  rw [mul_sub,U.s,hx]
  ring

theorem unit_ratio {a b x y t : ℝ} (ht : t ≠ 0) (h : t * a = U.R * x)
    (k : t * b = U.R * y) : a / b = x / y := by
  rw [← mul_div_mul_left a b ht,h,k,mul_div_mul_left _ _ U.rp.ne']

theorem standardized :
    U.P.price = (1 - U.G.b * U.G.Δ) / (1 - U.G.a * U.G.Δ)*
      ((1 + U.G.b * U.G.d) / (1 + U.G.a * U.G.d)) *
        ((1 + U.G.b * U.G.y) / (1 + U.G.a * U.G.y)) := by
  unfold Bridge112.Positions.price
  rw [U.unit_ratio U.G.Δp.ne' (U.first U.b) (U.first U.a),
    U.unit_ratio U.G.dp.ne' (U.far U.b U.d) (U.far U.a U.d),
    U.unit_ratio U.G.yp.ne' (U.far U.b U.y) (U.far U.a U.y)]

theorem price_bound : U.G.L < U.G.m0 := by
  have hh := U.price
  rw [U.standardized] at hh
  let G := U.G
  change 1 < (1-G.b*G.Δ)/(1-G.a*G.Δ)*
      ((1+G.b*G.d)/(1+G.a*G.d))*((1+G.b*G.y)/(1+G.a*G.y)) at hh
  change G.L < G.m0
  have he := sub_pos.mpr ((mul_lt_of_lt_one_right G.ap G.D1).trans G.a1)
  have u_0 := G.bp
  have u_1 := G.ap
  have u_2 := G.dp
  have u_3 := G.yp
  unfold Geometry.L Geometry.m0
  have he' : 0 < 1-G.Δ*G.a := by rwa [mul_comm]
  field_simp at hh ⊢
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr G.ba).le
  linarith only [hh]

theorem margin {x v : ℝ} (hx : U.R * x = U.P.s - v) :
    U.P.margin v = U.G.rate x := by
  have he : U.R*(1-x) = v-U.P.r := by
    rw [mul_sub,mul_one,hx,R]
    ring
  unfold Bridge112.Positions.margin Geometry.rate
  rw [← he,← U.z,mul_div_mul_left _ _ U.rp.ne',
    ← U.shift U.a,← U.shift hx,mul_div_mul_left _ _ U.rp.ne']
  rw [U.shift U.a,U.shift hx,U.unit_ratio U.G.hp.ne' (U.far hx U.h) (U.far U.a U.h),
    U.unit_ratio U.G.dp.ne' (U.far U.a U.d) (U.far hx U.d)]

theorem gain {x v : ℝ} (hx : U.R * x = U.P.s - v) :
    U.P.gain v = x / U.G.a * U.G.rate x := by
  rw [Bridge112.Positions.gain,U.margin hx,← hx,← U.a,mul_div_mul_left _ _ U.rp.ne']

end Distances

namespace Units

variable (U : Units)

theorem far {x v e y : ℝ} (hx : U.R * x = U.P.s - v) (he : e * (y - U.P.s) = U.R) :
    e * (y - v) = U.R * (1 + x * e) := U.coordinates.far hx he

theorem unit_ratio {a b x y t : ℝ} (ht : t ≠ 0) (h : t * a = U.R * x)
    (k : t * b = U.R * y) : a / b = x / y := U.coordinates.unit_ratio ht h k

end Units

end
end SPR.N8.Scale44
