import SPR.N8.Data33.Even
import SPR.N8.Data33.Odd

/-!
# Common units for the last five contacts
-/

namespace SPR.N8.Tail33

noncomputable section

/-- The pivot has coordinate 0 and x has coordinate 1.
The physical origin has coordinate -τ and the first upper odd root -a.
B and T are the even sum gap and the physical early root product
measured in these units. The two gains are represented by θ and β. -/
structure Frame where
  τ : ℝ
  a : ℝ
  o : ℝ
  B : ℝ
  T : ℝ
  θ : ℝ
  β : ℝ
  i : ℝ
  A : ℝ
  v : ℝ
  d : ℝ
  k : ℝ
  h : ℝ
  Y : ℝ
  γ : ℝ
  n : ℝ
  y : ℝ
  j : ℝ
  p : ℝ
  N : ℝ
  δ : ℝ
  q : ℝ
  l : ℝ
  O : ℝ
  U : ℝ → ℝ

namespace Frame

variable (R : Frame)

def z := R.n - 1
def m := 1 - R.v
def E := R.n - R.v
def D := R.δ - R.n
def C := R.δ - 1
def P := R.p - R.n
def Q := R.q - R.n
def L := R.l - R.n
def g := R.n - R.h
def H := 1 - R.i
def s := R.m / (R.n + R.m)
def K := R.k - R.A
def debit := R.B * (R.γ - R.i) - R.T
def free := R.γ - R.Y - R.B
def slack := R.O - R.δ - R.free

/-- The gain read relative to the pivot. -/
def χ (t : ℝ) := R.U t / R.β

/-- The other factors in the upper angle and lower odd gain. -/
def f (t : ℝ) := 1 + (R.A - R.i + R.B + R.T / (t + R.τ)) / (t - R.A)
def b (t : ℝ) := R.θ * (t + R.a) / (t + R.a + R.o)

/-- The common two-pole function, with unshifted gain divided out. -/
def line (t : ℝ) := R.h * R.l * R.Y * R.O / (R.d * R.j * R.N) *
    ((R.d - t) * (R.j - t) / ((R.h - t) * (R.l - t)))

end Frame

/-- Ordering on the same physical translated axes. -/
structure Order (R : Frame) : Prop where
  τp : 0 ≤ R.τ
  ap : 0 ≤ R.a
  op : 0 < R.o
  ip : 0 < R.i
  iA : R.i < R.A
  Av : R.A < R.v
  vd : R.v < R.d
  d1 : R.d < 1
  k1 : 1 < R.k
  kh : R.k < R.h
  hn : R.h < R.n
  kY : R.k < R.Y
  Yg : R.Y < R.γ
  gn : R.γ < R.n
  ny : R.n < R.y
  yj : R.y < R.j
  jp : R.j < R.p
  pN : R.p < R.N
  Nd : R.N < R.δ
  dq : R.δ < R.q
  ql : R.q < R.l
  dO : R.δ < R.O

/-- The coefficient constraints in the translated units. -/
structure Bounds (R : Frame) : Prop where
  θp : 0 < R.θ
  θ1 : R.θ ≤ 1
  βp : 0 < R.β
  Bp : 0 < R.B
  Tp : 0 < R.T
  debit : R.T * (R.γ + R.τ) ≤ R.debit * (R.δ - R.i)
  paid : (R.Y + R.i + 2 * R.τ) * R.slack + R.debit ≤ R.free * (R.δ - R.Y)
  slack : 0 ≤ R.slack
  gap : R.o * (R.n - R.A + R.k) ≤ R.K * (R.n - R.A)
  odd : R.n + (R.K - R.o) ≤ R.θ * R.N

/-- The five selected contacts after separating the two simple poles.
The first contact and the third and fourth contacts enter elsewhere. -/
structure Readings (R : Frame) : Prop where
  atV : R.line R.v = R.χ R.v * ((R.v - R.i) / (R.v - R.A)) *
    (R.Y - R.v) * ((R.O - R.v) / (R.N - R.v))
  atX : -R.line 1 = R.χ 1 * R.b 1 * R.H * ((R.Y - 1) / (R.k - 1)) *
    ((R.O - 1) / R.z)
  atY : R.line R.y = R.χ R.y * R.f R.y * R.b R.y *
    ((R.y - R.A) / (R.y - R.k)) * ((R.y - R.γ) / (R.y - R.n)) * (R.δ - R.y)
  atLast : ∀ t, t = R.p ∨ t = R.q →
    R.line t = R.χ t * R.f t * (R.γ - t) * ((R.δ - t) / (R.N - t))

/-- Conditions common to the two pivot choices. -/
structure Valid (R : Frame) : Prop extends Order R, Bounds R, Readings R

end
end SPR.N8.Tail33
