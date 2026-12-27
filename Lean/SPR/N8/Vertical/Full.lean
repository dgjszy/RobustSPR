import SPR.N8.Vertical.Exclude
import SPR.N8.Horizontal.Readings

/-!
# Additional data for the separated pair

The logarithmic readings use the same head slope, bounded above by D.
The third reading is at a single imaginary point of the transformed spectrum.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame)

namespace Data
variable (F : Data)

def extent := F.f + 2*F.h + F.s + F.k*(1+F.u*F.v)

def slope :=
  F.A + F.B - F.A * F.B * F.C.m / F.C.e ^ 2 + F.A * F.B*
    (F.s / (F.u * F.k) + F.s / (F.v * F.k) - F.s / F.C.N)

def price := F.s^2*F.h*F.extent/(F.f*F.h)^2

def U := F.u*F.k/F.s

/-- A circle reading before dividing through by the leading squared norm. -/
def Circle (b : ℝ) :=
  b ^ 4 * (b ^ 2 + F.f ^ 2) * (b ^ 2 + F.h ^ 2) ≤
    (b ^ 2 + (F.u * F.k) ^ 2) * (b ^ 2 + (F.v * F.k) ^ 2) * (b ^ 2 + F.s ^ 2) * (b ^ 2 + F.h ^ 2) +
    2 * F.extent * b * Real.sqrt (b ^ 2 + F.h ^ 2) * (b ^ 2 + F.s ^ 2) ^ 2 *
      Real.sqrt (b ^ 2 + F.s ^ 2)

end Data

/-- The three readings are proved from the same physical spectra. -/
structure Full extends Scale where
  hard : C.e < O
  far : C.n ≤ C.g
  gap : 2*(O-A)*(O-B) ≤ (O-C.e)*(1+toData.U+2*O-(A+B))
  early : A*B*toData.slope ≤ O^2*toData.price
  circle : toData.Circle (w/6)

end
end SPR.N8.Vertical
