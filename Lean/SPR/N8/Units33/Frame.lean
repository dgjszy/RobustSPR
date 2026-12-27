import SPR.N8.Tail33.Frame

/-!
# Physical gains and translation to a common tail frame
-/

namespace SPR.N8.Data33

noncomputable section

namespace Frame

variable (B : Frame)

/-- Early rational factor. -/
def U (t : ℝ) := (t - B.r) * (t - B.s) / ((t - B.c) * (t - B.ξ))

/-- The late-root reference gain. -/
def W (t : ℝ) := (B.h - t) * (B.Y - t) * (B.l - t) * (B.O - t) / ((B.d - t) * (B.j - t) * (B.N - t))

def phi (t : ℝ) := (t - B.ρ) * (t - B.π) / (t * (t - B.A))
def oddRatio (t : ℝ) := B.θ * (t - B.ξ) / (t - B.η)
def response (t : ℝ) := B.G * ((B.d - t) * (B.j - t) / ((B.h - t) * (B.l - t)))

def scale (u : ℝ) := B.x - u
def atCoord (u t : ℝ) := (t - u) / B.scale u
def back (u t : ℝ) := u + B.scale u * t

/-- A pivot is a physical position between ξ (inclusive) and i (exclusive).
All 17 late roots and observations are read from the original data. -/
def tail (u : ℝ) : Tail33.Frame where
  τ := u / B.scale u
  a := (u - B.ξ) / B.scale u
  o := B.shift / B.scale u
  B := B.gap / B.scale u
  T := B.prod / B.scale u ^ 2
  θ := B.θ
  β := B.G / B.W u
  i := B.atCoord u B.i
  A := B.atCoord u B.A
  v := B.atCoord u B.v
  d := B.atCoord u B.d
  k := B.atCoord u B.k
  h := B.atCoord u B.h
  Y := B.atCoord u B.Y
  γ := B.atCoord u B.γ
  n := B.atCoord u B.n
  y := B.atCoord u B.y
  j := B.atCoord u B.j
  p := B.atCoord u B.p
  N := B.atCoord u B.N
  δ := B.atCoord u B.δ
  q := B.atCoord u B.q
  l := B.atCoord u B.l
  O := B.atCoord u B.O
  U := fun t => B.U (B.back u t)

end Frame

/-- Admissible physical change of origin. -/
structure Pivot (B : Frame) (u : ℝ) : Prop where
  lower : B.ξ ≤ u
  upper : u < B.i

end
end SPR.N8.Data33
