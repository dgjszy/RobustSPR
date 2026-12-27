import SPR.N9.Pole44.Slope
import SPR.N8.Scale44.Model

/-!
# A common choice of distance unit for both shifted orientations
-/
namespace SPR.N9.Pole44
noncomputable section

open SPR.N8 SPR.N8.Scale44

/-- Actual rows and their distance comparisons, including the width at w. -/
structure Coord where
  P : Rows
  sep : P.a + P.b < P.r + P.s
  price : 1 < P.price
  zy : P.z < P.h

namespace Coord

variable (U : Coord)

def coordinates : Distances := ⟨U.P.toPositions,U.sep,U.price,U.zy⟩

def R := U.P.s - U.P.r
def G := U.coordinates.G

theorem rp : 0 < U.R := U.coordinates.rp
theorem s : U.R * U.G.s = U.P.s := U.coordinates.s
theorem z : U.R * U.G.z = U.P.a - U.P.r := U.coordinates.z
theorem a : U.R * U.G.a = U.P.s - U.P.a := U.coordinates.a
theorem b : U.R * U.G.b = U.P.s - U.P.b := U.coordinates.b
theorem c : U.R * U.G.c = U.P.s - U.P.c := U.coordinates.c
theorem w : U.R * U.G.w = U.P.s - U.P.w := U.coordinates.w
theorem i : U.R * U.G.i = U.P.s - U.P.η := U.coordinates.i
theorem δ : U.G.Δ * (U.P.s - U.P.τ) = U.R := U.coordinates.δ
theorem d : U.G.d * (U.P.d - U.P.s) = U.R := U.coordinates.d
theorem x : U.G.x * (U.P.x - U.P.s) = U.R := U.coordinates.x
theorem y : U.G.y * (U.P.z - U.P.s) = U.R := U.coordinates.y
theorem h : U.G.h * (U.P.h - U.P.s) = U.R := U.coordinates.h
theorem j : U.G.j * (U.P.j - U.P.s) = U.R := U.coordinates.j
theorem l : U.G.l * (U.P.l - U.P.s) = U.R := U.coordinates.l
theorem K : U.G.K * (U.P.β - U.P.s) = U.R := U.coordinates.K
theorem N : U.G.N * (U.P.N - U.P.s) = U.R := U.coordinates.N

theorem far {x v e y : ℝ} (hx : U.R * x = U.P.s - v) (he : e * (y - U.P.s) = U.R) :
    e * (y - v) = U.R * (1 + x * e) := U.coordinates.far hx he

theorem unit_ratio {a b x y t : ℝ} (ht : t ≠ 0) (h : t * a = U.R * x)
    (k : t * b = U.R * y) : a / b = x / y := U.coordinates.unit_ratio ht h k

theorem difference {x v y t : ℝ} (hx : U.R * x = U.P.s - v) (hy : U.R * y = U.P.s - t) :
    U.R * (x - y) = t - v := U.coordinates.difference hx hy

end Coord

/-- The original upper bound plus the cost of the simple pole. -/
def allowance (G : Geometry) := G.alpha + (G.i-G.w)/(1-G.w)

/-- Inequalities in units of the first weak gap. -/
structure Start (G : Geometry) : Prop where
  price : G.L < G.m0
  chord : G.b/G.a * G.rate G.b * ((G.b-G.w)/(G.a-G.w)) < (G.b-G.c)/(G.a-G.c)
  toll : (G.i-G.w)*(G.a-G.c)*(G.w/G.a*G.rate G.w)/((G.c-G.w)*(G.a-G.w)) <
    1-(G.i-G.w)*(G.K/(1+G.w*G.K)+G.N/(1+G.w*G.N)) + (G.i-G.w)/(1-G.w)

namespace Coord
variable (U : Coord)

theorem start : Start U.G := by
  let C := U.coordinates
  have hw : U.R * (1 - U.G.w) < U.P.w := by
    rw [mul_sub,mul_one,U.w,R]
    linarith only [U.P.rp]
  have hh : (U.P.w - U.P.η)/U.P.w < (U.G.i - U.G.w)/(1 - U.G.w) := by
    rw [div_lt_div_iff₀ U.P.wp (sub_pos.mpr U.G.w1),← U.difference U.i U.w]
    linarith only [mul_lt_mul_of_pos_left hw (sub_pos.mpr U.G.wi)]
  have ht := U.P.toll.trans (U.P.slope_cost.trans (add_lt_add_right hh _))
  change Start C.G
  have hc := U.P.chord
  change C.P.gain C.P.b * ((C.P.w - C.P.b) / (C.P.w - C.P.a)) <
    (C.P.c - C.P.b) / (C.P.c - C.P.a) at hc
  change (C.P.w - C.P.η) * (C.P.c - C.P.a) * C.P.gain C.P.w /
    ((C.P.w - C.P.c) * (C.P.w - C.P.a)) <
    C.allowance + (C.G.i - C.G.w)/(1 - C.G.w) at ht
  refine ⟨C.price_bound,?_,?_⟩
  · have hh := hc
    rw [C.gain C.b,← C.difference C.b C.w,← C.difference C.a C.w,
      ← C.difference C.b C.c,← C.difference C.a C.c,
      mul_div_mul_left _ _ C.rp.ne',mul_div_mul_left _ _ C.rp.ne'] at hh
    exact hh
  · have hh := ht
    rw [C.gain C.w,← C.difference C.i C.w,← C.difference C.a C.c,
      ← C.difference C.c C.w,← C.difference C.a C.w,C.alpha] at hh
    have hr := C.rp
    have hw := sub_pos.mpr C.G.wa
    have hc := sub_pos.mpr C.G.wc
    convert hh using 1
    field_simp

end Coord
end
end SPR.N9.Pole44
