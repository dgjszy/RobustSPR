import SPR.N8.Return12.Frame

/-!
# The early prices in units of i minus η
-/

namespace SPR.N8.Head12

noncomputable section

/-- q is the second contact, d the lower odd root and p the price at d.
The remaining late positions are measured from d. -/
structure Frame where
  q : ℝ
  r : ℝ
  d : ℝ
  ρ : ℝ
  π : ℝ
  b : ℝ
  c : ℝ
  s : ℝ
  e : ℝ
  Y : ℝ
  k : ℝ
  h : ℝ
  n : ℝ
  p : ℝ
  R₀ : ℝ
  Rq : ℝ
  Rb : ℝ

namespace Frame

variable (R : Frame)
def i := 1 + R.d
def t := R.d + R.e
def u := R.r / R.q
def g := (R.c - R.r) / (R.i - R.r)
def S := R.t + (1 - R.e) * R.g
def ω := R.i / (R.t + R.q)
def f := 1 - R.q / (1 + R.t)
def M := 1 + R.d / (4 + R.d)
def Ps := R.r * R.i * R.S / (R.d * R.c)
def Pa := (1 - R.u) * (1 - R.q) * (R.S - R.q) / (R.c - R.q)
def ell := R.S / (R.g * (R.S - R.r)) * ((R.π - R.c) / (R.π - R.ρ))
def charge (z : ℝ) := R.p * ((R.k + z) / R.k) * (R.h / (R.h + z))

end Frame

/-- Ordered contacts and distances supplied by the physical scene. -/
structure Order (R : Frame) : Prop where
  rp : 0 < R.r
  rq : R.r < R.q
  qρ : R.q < R.ρ
  ρd : R.ρ < R.d
  ep : 0 < R.e
  tπ : R.t < R.π
  πb : R.π < R.b
  bs : R.b < R.s
  si : R.s < R.i
  ρc : R.ρ < R.c
  cπ : R.c < R.π
  sum : R.ρ + R.π < R.i
  ek : 1 + R.e < R.k
  kY : R.k < R.Y
  kh : R.k < R.h
  hn : R.h < R.n
  Yn : R.Y < R.n
  Rp : 0 < R.R₀
  Rqp : 0 < R.Rq
  Rbp : 0 < R.Rb

/-- The price and the restrictions imposed by the late contacts. -/
structure Late (R : Frame) : Prop where
  p1 : 1 < R.p
  rate : min (3 / 2) (1 + R.e * ((R.n - R.k) / (R.k - R.e)) / 2) < R.p
  lower : R.k * R.n / ((R.k - R.e) * (R.n - R.e)) * ((R.h - R.e) / R.h) < R.p
  span : R.n * (R.n - R.e) < R.h * (R.n - R.k + (R.n - R.e))

/-- All three observations with a common set of far roots. -/
structure Valid (R : Frame) : Prop extends Order R, Late R where
  cap : (R.s - R.t) * (R.i - R.r) < (R.i - R.t) * (R.c - R.r)
  far₀ : (R.π + R.ρ) * R.R₀ < R.i
  farq : (R.π - R.q + (R.ρ - R.q)) * R.Rq < R.i - 2 * R.q
  dropq : R.Rq * (R.Y + R.d - R.q) < R.R₀ * (R.Y + R.d)
  simple : R.Rb * (R.Y + R.d - R.b) < R.n + R.d - R.b
  dropb : R.Rb * (R.Y + R.d - R.b) / (R.n + R.d - R.b) < R.R₀ * (R.Y + R.d) / (R.n + R.d)
  atZ : R.charge R.d * (R.c * R.d) < R.r * R.s * R.i
  atQ : R.charge (R.d - R.q) * ((R.c - R.q) * (R.d - R.q)) * R.q <
    (R.q - R.r) * (R.s - R.q) * (R.ρ - R.q) * (R.π - R.q) * R.Rq
  atB : R.b * (R.b - R.c) * (R.b - R.t) * (R.i - R.b) <
    (R.b - R.r) * (R.s - R.b) * (R.b - R.ρ) * (R.b - R.π) * R.Rb

end
end SPR.N8.Head12
