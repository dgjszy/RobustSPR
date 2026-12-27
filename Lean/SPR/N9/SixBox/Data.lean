import SPR.N9.Rebate.Loss

/-!
# Six positions in the joint chart and the two amplitude factors
-/
namespace SPR.N9.SixBox
noncomputable section

/-- The odd reciprocal endpoint η is kept for the actual row inequalities,
but never needs an independent subdivision. -/
structure Point where
  H : ℝ
  D : ℝ
  B : ℝ
  T : ℝ
  b : ℝ
  x : ℝ
  η : ℝ
  p : ℝ
  r : ℝ
  half : 1 / 2 < H
  hb : H < B
  bd : B < D
  d1 : D < 1
  tp : 0 < T
  th : T < H
  ep : 0 < η
  eb : η < b
  bx : b < x
  x1 : x < 1
  pp : 0 < p
  rp : 0 < r

/-- Remaining distance after paying for the three right-hand poles. -/
def width (D B k t : ℝ) :=
  1 / (1 / (1 - t) + D / (1 - D * t) + k / (1 - B * t))

namespace Point
variable (P : Point)

def k := 2 * P.B - P.T
def Z := width P.D P.B P.k P.b
def s := P.b + P.Z
def Y := (1 - P.s) / P.Z
def e := P.x - P.η
def J := P.D / P.H * P.p * P.r
def g := 1 + P.B + P.H - P.T
def M := P.T / P.H + P.T / P.D
def t := max 0 (1 - (2 * P.H - 1) / P.T)

/-- Conditions derived from the same positive-gain ten-row realization.
The origin and tail cutoffs are the true ones in this orientation. -/
structure Tests : Prop where
  limit : P.x < P.s
  low : P.η < P.x / (1 + P.g * P.x)
  odd : P.B < 1 / (1 + P.e)
  direct : P.p < (P.x + P.Z) / (1 + P.e)
  reverse : P.r < Rebate.cap P.M P.t
  surplus : 1 < P.J
  tangent : (1 + P.e) * ((1 - P.b * P.D) * (1 - P.b * P.B) * (1 - P.b * P.T)) <
    P.D / P.H * P.r * (P.b / (P.b - P.η)) * (P.Z * (2 + P.Z / (P.b - P.η)))
  late : (1 - P.H) * (1 - P.B) * (P.Y * P.x / (1 + P.Y * P.x)) * (1 + P.e) *
    (1 + P.D * P.e / (1 - P.D * P.x)) < 1 - P.D
  early : 1 - P.D < (1 - P.H) * (P.D - P.B) *
    ((P.s * (P.Z / (P.Z + (1 - P.H * P.s) * P.x)) +
      (1 - 1 / P.J) * (1 / P.H - P.b)) / (1 - P.B * P.s))
end Point

end
end SPR.N9.SixBox
