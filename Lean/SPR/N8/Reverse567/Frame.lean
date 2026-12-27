import SPR.N8.Reverse567.Layout

/-!
# Normalized spectra of the reflected family

Divide by the two lower even leading coefficients. Only one of the
true even scales is set to one.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

/-- Each true odd scale includes the common amplitude of the weak odd axis. -/
structure Frame extends Layout where
  f : ℝ
  g : ℝ
  G : ℝ
  fp : 0 < f
  gp : 0 < g
  Gp : 0 < G

namespace Frame

variable (B : Frame)

def E (t : ℝ) := B.f * B.highE t - B.lowE t

def D (t : ℝ) := B.G * B.highH t - B.g * B.lowH t

def even (e : Bool) (t : ℝ) := if e then B.f * B.highE t else B.lowE t

def odd (o : Bool) (t : ℝ) := if o then B.G * B.highH t else B.g * B.lowH t

def corner (e o : Bool) (t : ℝ) := B.X t * B.even e t + B.T t * B.odd o t

/-- The common comparison scale evaluated before the first odd pole. -/
def W (t : ℝ) :=
  (B.h - t) * (B.Y - t) * (B.l - t) * (B.O - t) / ((B.d - t) * (B.j - t) * (B.N - t))

def U (t : ℝ) := (t-B.r)*(t-B.s)/((t-B.c)*(t-B.ξ))

def price (w : ℝ) := B.W w * (1-B.α/w)

/-- The two width inequalities apply to the very same pair of polynomials
at all positive arguments. The last nine equations are in increasing order. -/
structure Data : Prop where
  zero : B.E 0 = 0
  ep : ∀ t, 0 < t → 0 < B.E t
  dp : ∀ t, 0 < t → 0 < B.D t
  dm : ∀ {x y}, 0 < x → x < y → B.D x ≤ B.D y
  em : ∀ {x y}, 0 < x → x < y → B.E x * y ≤ B.E y * x
  e4 : ∀ {x y}, 0 < x → x < y → B.E y * x^4 ≤ B.E x * y^4
  nn : ∀ e o t, 0 < t → 0 ≤ B.corner e o t
  rowZ : B.corner false false B.z = 0
  rowA : B.corner true false B.a = 0
  rowB : B.corner true true B.b = 0
  rowU : B.corner false true B.u = 0
  rowV : B.corner false true B.v = 0
  rowX : B.corner false false B.x = 0
  rowY : B.corner true false B.y = 0
  rowP : B.corner true true B.p = 0
  rowQ : B.corner true true B.q = 0

end Frame

end
end SPR.N8.Reverse567
