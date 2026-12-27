import SPR.N8.Shared44.First
import SPR.N8.Shared44.Second
import SPR.N8.Shared44.Interior
import SPR.N9.Tariff.Close

/-!
# The last two odd roots and the negative real root of the lower spectrum
-/

namespace SPR.N9.FourthPair

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 SPR.N8.Shared44.Shape

/-- Reciprocal late positions in the same unit as the early readings. -/
structure Tail (G : Geometry) where
  ω : ℝ
  ζ : ℝ
  o : ℝ
  μ : ℝ
  op : 0 < o
  ow : o < ω
  wz : ω < ζ
  zl : ζ < G.l
  mp : 0 < μ
  ms : μ < 1 / G.s

namespace Tail

variable {G : Geometry} (Q : Tail G)

theorem wp : 0 < Q.ω := Q.op.trans Q.ow
theorem zp : 0 < Q.ζ := Q.wp.trans Q.wz
theorem zj : Q.ζ < G.j := Q.zl.trans G.lj
theorem wj : Q.ω < G.j := Q.wz.trans Q.zj
theorem m1 : Q.μ < 1 := Q.ms.trans (G.Dp.trans G.D1)

def f (t : ℝ) := (1 - Q.ω * t) ^ 2 * (1 + Q.μ * t)
def Z (t : ℝ) := ((1 - G.x * t) * (1 - G.y * t)) ^ 2 * ((1 + G.Δ * t) ^ 2 * Q.f t)
def tail (t : ℝ) := (1 - Q.ζ * t) * (1 - Q.o * t)
def slope := 1 / G.s + 1 / G.c + 1 / G.i - G.d - G.j - G.K - G.N - 2 * G.Δ + 2 * G.x + 2 * G.y+
  2 * Q.ω - Q.μ - Q.ζ - Q.o
def weight := φ G * (1 + G.b * Q.o)

theorem phi1' : 1 < Q.weight :=
  (phi1 G).trans (lt_mul_of_one_lt_right (phi_pos G) (lt_add_of_pos_right _ (mul_pos G.bp Q.op)))

/-- Same two widths and the same lower spectrum throughout. -/
structure Readings where
  F : ℝ → ℝ
  E : ℝ → ℝ
  smooth : Differentiable ℝ (fun t => F t - E t)
  rise : E (-G.b) ≤ E 0
  base : ∀ t, Q.Z t = od G t * low G t * Q.tail t + ev G t * (F t - E t)
  touch : ev G (-G.b) * F (-G.b) + od G (-G.b) * low G (-G.b) * Q.tail (-G.b) = 0
  node : F 0 < (-F (-G.b)) * fee G / (1 + G.b * Q.ζ)
  window : ∀ t, 0 < t → G.d * t < 1 → G.θ * od G t * (1 - Q.ζ * t) < Q.Z t

end Tail

end
end SPR.N9.FourthPair

