import SPR.N9.Plane.Weight

/-!
# The common scalar tests before eliminating either auxiliary distance
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

def limit (w : ℝ) := P.p + (P.q - P.p) / (1 - w)
def affordable (w r : ℝ) :=
  P.G * (P.z + r) * (P.limit w + r) < P.Y * (P.c + r) * (P.p + r)

/-- A simultaneous consequence of the same cubic comparison. -/
structure Tests : Prop where
  small : P.a < P.b * P.h
  root : P.lam * (1 - P.b) < P.b * (1 + P.p)
  odd : (1 + P.μ * P.p) ^ 4 * P.q * P.b * P.h ^ 2 < (P.q - P.p) * (P.p + P.b) * (P.p + P.h) ^ 2
  u : (P.u - P.z) * (P.q - P.u) * P.G < P.u * (P.c - P.u) * P.M P.u
  v : (P.v - P.z) * (P.v - P.p) < (P.v - P.c) * (P.v + P.b) * P.M P.v
  fourth : P.affordable P.ω P.r
  pos : 0 < 1 - P.n * (1 - P.h)
  central : P.a * (1 - P.n * (1 - P.h) + P.n * (1 - P.b) * (1 - P.t)) <
    P.b * P.t * (1 - P.n * (1 - P.h))
  first : P.falls P.first
  last : P.falls P.last

end Data

end
end SPR.N9.Plane
