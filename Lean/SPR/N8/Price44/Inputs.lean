import SPR.N8.Price44.Model

/-!
# The early price bounds, an interior reading, and the two joint inequalities
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

/-- Reading the same pair of distances in the two windows. -/
structure EarlyInputs (A : Model) : Prop where
  near : A.z ≤ A.u * A.l / (1 - A.t * A.J)
  offset : A.z * A.H ≤ A.m
  room : A.h ≤ 1 - A.H - (A.m - A.z * A.H) * (A.J - A.t)
  alpha : 0 < A.alpha
  rate : A.V ≤ A.alpha * A.h / ((1 - A.h) * A.rho + A.i * A.h)
  slope : A.F ≤ A.h * (1 + A.alpha / A.rho)
  g₁ : A.l ^ 2 ≤ A.g * A.i
  g₂ : A.l ^ 2 * (1 - A.i) / A.b ≤ A.g * A.i
  g₃ : (1 - A.i) * (1 - A.t * A.J + (A.b - A.z) * (1 - A.t) * (1 - A.J)+
    A.H * (1 - A.z * (1 - A.t)) * (1 - A.z * (1 - A.J)) / A.b) ≤ A.g * A.i

/-- The remaining charges depend on the degree of the last factor. -/
structure Inputs (A : Model) extends EarlyInputs A where
  first : A.g * A.dB * (A.m + (1 - A.m) / A.k) ^ 2 <
    A.H * (A.d + A.V + A.m * A.F * A.psi)
  second : 27 / 4 * A.g * (1 - A.z * A.H) * A.t * A.J * A.d <
    A.F * A.H * A.l * (1 - A.b) * A.P ^ 3
  sign : 0 < A.left
  cubic : A.right < 4 * A.j * A.left ^ 3

end
end SPR.N8.Price44
