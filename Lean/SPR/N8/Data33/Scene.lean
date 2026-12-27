import SPR.N8.Grid33.Basic

/-!
# A physical coordinate system for both 33 words
-/

namespace SPR.N8.Data33

noncomputable section

open Polynomial General General.RadiusBound Five


/-- The first nine variables denote the contacts in increasing order,
with w the earlier of the two consecutive contacts on quadrant 3.
The two amplitudes absorb the ratio of the weak leading coefficients. -/
structure Frame where
  z : ℝ
  a : ℝ
  b : ℝ
  w : ℝ
  v : ℝ
  x : ℝ
  y : ℝ
  p : ℝ
  q : ℝ
  ρ : ℝ
  η : ℝ
  ξ : ℝ
  π : ℝ
  i : ℝ
  A : ℝ
  k : ℝ
  Y : ℝ
  γ : ℝ
  n : ℝ
  N : ℝ
  δ : ℝ
  O : ℝ
  r : ℝ
  s : ℝ
  h : ℝ
  l : ℝ
  c : ℝ
  d : ℝ
  j : ℝ
  g : ℝ
  G : ℝ

namespace Frame

variable (B : Frame)

/-- Weak even axis, normalized to leading coefficient one. -/
def X (t : ℝ) := (B.r-t)*(B.s-t)*(B.h-t)*(B.l-t)

/-- Weak odd axis, normalized to leading coefficient minus one. -/
def C (t : ℝ) := (B.c-t)*(B.d-t)*(B.j-t)

/-- The negative of the divided lower even axis. -/
def L (t : ℝ) := (B.i-t)*(B.Y-t)*(B.O-t)

/-- The upper even axis. -/
def F (t : ℝ) := (B.ρ-t)*(B.π-t)*(B.γ-t)*(B.δ-t)

/-- Lower odd axis with its positive amplitude. -/
def minus (t : ℝ) := B.g * ((B.η-t)*(B.k-t)*(B.n-t))

/-- Upper odd axis with its positive amplitude. -/
def plus (t : ℝ) := B.G * ((B.ξ-t)*(B.A-t)*(B.N-t))

/-- Lower-even lower-odd pairing after division. -/
def S (t : ℝ) := B.X t * (-B.L t) + B.C t * B.minus t

/-- Upper-even lower-odd pairing. -/
def P (t : ℝ) := B.X t * B.F t + t * B.C t * B.minus t

/-- Lower-even upper-odd pairing after division. -/
def Q (t : ℝ) := B.X t * (-B.L t) + B.C t * B.plus t

/-- Upper-even upper-odd pairing. -/
def K (t : ℝ) := B.X t * B.F t + t * B.C t * B.plus t

/-- Actual ordinary even width. -/
def E (t : ℝ) := B.F t + t * B.L t

/-- Ordinary odd width after the same positive rescaling as both odd axes. -/
def D (t : ℝ) := B.plus t - B.minus t

end Frame

/-- Positive even at the origin with nonnegative ordinary coefficients.
No monotonicity is assumed for the four spectra. -/
structure Width (f : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 ≤ t → 0 < f t
  poly : ∃ P : ℝ[X], P.natDegree ≤ 3 ∧ (∀ i, 0 ≤ P.coeff i) ∧ ∀ t, P.eval t = f t

/-- The shared physical order, prior to using individual amplitude equations. -/
structure Order (B : Frame) : Prop where
  z0 : 0 ≤ B.z
  zr : B.z < B.r
  ra : B.r < B.a
  ar : B.a < B.ρ
  re : B.ρ < B.η
  ex : B.η < B.ξ
  xp : B.ξ < B.π
  pi : B.π < B.i
  rc : B.ρ < B.c
  cp : B.c < B.π
  cs : B.c < B.s
  xs : B.ξ < B.s
  bs : B.b < B.s
  ab : B.a < B.b
  sw : B.s < B.w
  wi : B.w < B.i
  iA : B.i < B.A
  Av : B.A < B.v
  vd : B.v < B.d
  dx : B.d < B.x
  xk : B.x < B.k
  kY : B.k < B.Y
  Yg : B.Y < B.γ
  gn : B.γ < B.n
  ny : B.n < B.y
  yj : B.y < B.j
  jp : B.j < B.p
  pN : B.p < B.N
  Nd : B.N < B.δ
  dq : B.δ < B.q
  ql : B.q < B.l
  kh : B.k < B.h
  hn : B.h < B.n
  dO : B.δ < B.O

/-- The third contact in 011 and its additional zero endpoint. -/
structure First (B : Frame) : Prop where
  zero : B.z = 0
  eb : B.η < B.b
  bc : B.b < B.c
  atB : B.P B.b = 0

/-- The third contact in 012. No condition z = 0 is imposed here. -/
structure Second (B : Frame) : Prop where
  pb : B.π < B.b
  atB : B.K B.b = 0

/-- All eight shared row equations with the same two gains. -/
structure Readings (B : Frame) : Prop where
  atZ : B.S B.z = 0
  atA : B.P B.a = 0
  atW : B.Q B.w = 0
  atV : B.Q B.v = 0
  atX : B.S B.x = 0
  atY : B.P B.y = 0
  atP : B.K B.p = 0
  atQ : B.K B.q = 0

/-- Common necessary conditions on the limiting box. -/
structure Valid (B : Frame) : Prop extends Order B, Readings B where
  gp : 0 < B.g
  Gp : 0 < B.G
  even : Width B.E
  odd : Width B.D
  spectra : ∀ t, 0 ≤ t → 0 ≤ B.S t ∧ 0 ≤ B.P t ∧ 0 ≤ B.Q t ∧ 0 ≤ B.K t

end
end SPR.N8.Data33
