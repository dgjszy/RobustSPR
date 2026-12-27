import SPR.N9.Projection.Select

/-!
# The common high-distance test without a fourth contact

The two directions need different proofs of the projected angular estimate.
Only that estimate, the two early inequalities and the fourth price enter
the high-distance branch, once the gain and quartic test have been established.
-/
namespace SPR.N9.Plane.Data
noncomputable section

/-- The high branch uses no choice of a shortened segment. -/
structure Ridge (P : Data) : Prop where
  high : 1 / 2 < P.h
  Y1 : P.Y < 1
  near : P.G * (P.q - P.p) * (1 - P.z / P.p) < (P.c - P.p) * P.M P.u
  v : (P.v - P.z) * (P.v - P.p) < (P.v - P.c) * (P.v + P.b) * P.M P.v
  odd : (1 + P.μ * P.p) ^ 4 * P.q * P.b * P.h ^ 2 <
    (P.q - P.p) * (P.p + P.b) * (P.p + P.h) ^ 2
  fourth : P.affordable P.ω P.r
  projected : ∀ {d Z C : ℝ}, P.Range d → P.s ≤ d → 0 ≤ Z → P.Gap Z C →
    P.proj d * (C + P.h) * (Z + P.b) < C - Z

theorem Tests.ridge {P : Data} (g : P.Tests) : P.Ridge :=
  ⟨g.high,g.Y1,g.near,g.v,g.odd,g.fourth,fun w h hz u => g.projected w h hz u⟩

namespace Ridge
variable {P : Data} (g : P.Ridge)
include g

theorem s1 : P.s < 1 := by
  have he := P.ss.trans_lt g.Y1
  nlinarith only [he,sq_nonneg (P.s - 1)]

theorem hs1 : P.h * P.s ^ 2 < 1 := by
  rw [P.ss]
  exact (mul_lt_of_lt_one_left P.Yp P.h1).trans g.Y1

theorem ends {w r : ℝ} (h : w ≤ P.ω) (hr : P.r ≤ r) :
    P.affordable w 0 ∨ P.affordable w r := by
  have hh := P.afford h P.w1 P.rp.le g.fourth
  have he := endpoint P.rp.le hr P.zp P.zp' P.zc P.Yp hh
  simpa only [affordable,add_zero] using he

end Ridge
end
end SPR.N9.Plane.Data
