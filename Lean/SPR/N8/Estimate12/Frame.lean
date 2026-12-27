import SPR.N8.Return12.Rate

/-!
# Fifth and sixth contacts in units based at the lower odd root
-/

namespace SPR.N8.Estimate12

noncomputable section

/-- Translated coordinates with η = 0 and k = 1. G is divided by k−η
and θ is unchanged. The first three contacts are not moved here. -/
structure Frame where
  ξ : ℝ
  i : ℝ
  A : ℝ
  v : ℝ
  d : ℝ
  x : ℝ
  h : ℝ
  Y : ℝ
  n : ℝ
  j : ℝ
  p : ℝ
  N : ℝ
  δ : ℝ
  q : ℝ
  l : ℝ
  O : ℝ
  θ : ℝ
  G : ℝ
  u : ℝ
  w : ℝ

namespace Frame

variable (R : Frame)
def W (t : ℝ) := (R.h - t) * (R.Y - t) * (R.l - t) * (R.O - t) / ((R.d - t) * (R.j - t) * (R.N - t))
def response (t : ℝ) := R.G * ((R.d - t) * (R.j - t) / ((R.h - t) * (R.l - t)))
def τ := R.n / (R.θ * R.N * R.i)
def price := R.τ * (R.G / R.W 0)

def base : Return12.Frame := ⟨R.ξ, R.i, R.v, R.h, R.n, R.δ, R.q, R.τ, R.price⟩

end Frame

structure Order (R : Frame) : Prop where
  ξp : 0 < R.ξ
  ξi : R.ξ < R.i
  iA : R.i < R.A
  Av : R.A < R.v
  vd : R.v < R.d
  dx : R.d < R.x
  x1 : R.x < 1
  h1 : 1 < R.h
  hn : R.h < R.n
  Y1 : 1 < R.Y
  nj : R.n < R.j
  jp : R.j < R.p
  pN : R.p < R.N
  Nδ : R.N < R.δ
  δq : R.δ < R.q
  ql : R.q < R.l
  δO : R.δ < R.O

/-- Width inequalities, angular constraints and the two readings
retaining exactly the same weak odd root d. -/
structure Valid (R : Frame) : Prop extends Order R where
  gp : 0 < R.G
  θp : 0 < R.θ
  odd₁ : R.θ * R.N * (R.i + R.ξ) < R.n
  odd₂ : R.θ * R.N * R.i < (1 - R.ξ) * (R.n - R.ξ)
  shift : R.ξ * (1 - R.ξ) < (1 - R.ξ - R.i) * (R.n - R.i)
  gain : R.W R.ξ < R.G
  u1 : 1 < R.u
  w1 : 1 < R.w
  span : (R.p - R.v) * (R.q - R.v) < (R.n - R.v) * (R.l - R.v)
  location : (R.n - R.h) * (R.n - R.ξ) * (R.δ - R.v) * (R.q - R.v) <
    (R.h - R.v) * R.δ * (R.n - 1) * (R.q - R.n)
  atV : R.response R.v = R.u * ((R.v - R.i) / (R.v - R.A))*
    (R.Y - R.v) * ((R.O - R.v) / (R.N - R.v))
  atX : -R.response R.x = R.w * (R.θ * (R.x - R.ξ) / R.x) * (R.x - R.i)*
    ((R.Y - R.x) / (1 - R.x)) * ((R.O - R.x) / (R.n - R.x))

end
end SPR.N8.Estimate12
