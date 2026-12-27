import SPR.N8.Horizontal.Jet
import SPR.N8.Shared44.Parabola
import SPR.N8.Scale44.Model

/-!
# Common normalized readings at the root, the second node and in the odd window
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

def ev (G : Geometry) (t : ℝ) := (1+t)*t*(1-G.h*t)*(1-G.l*t)
def od (G : Geometry) (t : ℝ) := (1+t/G.s)*(1-G.d*t)*(1-G.j*t)*(1+t/G.c)
def low (G : Geometry) (t : ℝ) := (1-G.K*t)*(1-G.N*t)*(1+t/G.i)

namespace Shape

variable {G : Geometry} (Q : Shape G)

def Z (t : ℝ) :=
  ((1 - G.x * t) * (1 - G.y * t)) ^ 2 * ((1 + G.Δ * t) ^ 2 * Q.f t)

def slope := 1/G.s+1/G.c+1/G.i-G.d-G.j-G.K-G.N-2*G.Δ+2*G.x+2*G.y+2*Q.e

/-- The two end polynomials differ by the ordinary width. Normalization
by the spectrum at the root cancels the two true leading coefficients. -/
structure Readings where
  F : ℝ → ℝ
  E : ℝ → ℝ
  smooth : Differentiable ℝ (fun t => F t-E t)
  rise : E (-G.b) ≤ E 0
  base : ∀ t, Q.Z t = od G t * low G t + ev G t * (F t-E t)
  touch : ev G (-G.b)*F (-G.b) + od G (-G.b)*low G (-G.b) = 0
  node : F 0 < (-F (-G.b))*(G.i/(G.i-G.b))*(G.w/(G.b-G.w))/(1+G.b*G.j)
  window : ∀ t, 0 < t → G.d*t < 1 → G.θ*od G t < Q.Z t

end Shape

end
end SPR.N8.Shared44
