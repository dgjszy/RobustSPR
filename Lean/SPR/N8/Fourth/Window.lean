import SPR.N8.Fourth.Contact
import SPR.N8.Fourth.Endpoint
import SPR.N8.Horizontal.Gain

/-!
# Dimensionless data for the fourth cell

Distances from c are measured in units of w-c. Only the last two
outer roots y,j are used in the expression for the derivative.
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

/-- Normalized right-hand side for the logarithmic derivative. -/
def value (A B D Z J z : ℝ) :=
  2 / (z + A) + 2 / (z + B) - 1 / z + 1 / (D - z) - 2 / (1 - z) - 2 / (Z - z) + 1 / (J - z)

/-- Seven spectral inequalities in the common scale. -/
structure Window where
  A : ℝ
  B : ℝ
  P : ℝ
  C : ℝ
  U : ℝ
  V : ℝ
  D : ℝ
  Z : ℝ
  J : ℝ
  s : ℝ
  bp : 0 < B
  bP : B < P
  pa : P < A
  ac : A < C
  up : 0 < U
  uv : U < V
  vd : V < D
  dt : D < 1
  tz : 1 < Z
  zj : Z < J
  sp : 0 < s
  ss : s^2 = 1-D
  tri : U+V+B < 1
  endpt : 1/(1+C)+1/(1+P)+1+1/(1-U) < 2/(1+A)+2/(1+B)
  price : (1+s)^2 < A*B^2/(P*U*V)
  grow : A*B^2/(P*U*V) ≤ (D+B)^2*s^2/((D-U)*(D-V))*((D+A)/(D+P))
  hp : 0 < value A B D Z J U
  small : value A B D Z J U ≤ 4/(C+U)
  cap : value A B D Z J V ≤ 4/(C+V)
  mono : value A B D Z J V ≤ value A B D Z J U

namespace Window
variable (F : Window)

theorem pp : 0 < F.P := F.bp.trans F.bP
theorem ap : 0 < F.A := F.pp.trans F.pa
theorem cp : 0 < F.C := F.ap.trans F.ac
theorem ba : F.B < F.A := F.bP.trans F.pa
theorem vp : 0 < F.V := F.up.trans F.uv
theorem dp : 0 < F.D := F.vp.trans F.vd
theorem ud : F.U < F.D := F.uv.trans F.vd
theorem vt : F.V < 1 := F.vd.trans F.dt
theorem ut : F.U < 1 := F.uv.trans F.vt
theorem st : F.s < 1 := by nlinarith only [F.ss,F.dp]

end Window

end
end SPR.N8.Fourth
