import SPR.N9.WindowCalc.Tile

/-!
# High-root phase of one low-window iteration

Gain bounds are computed first. Then both low inputs are lowered before
charging the square, and the resulting distance is used for a new fee.
-/

namespace SPR.N9.WindowCalc
open Dyadic

variable (c : Tile) (s : State)

/-- Common lower estimate for the high-root mass. -/
def mass := hi c.baseN (divD (scale + s.n) c.X - (c.P + c.R))

/-- Lower bound for C times the square of x. -/
def energy :=
  hi (mulD c.y (minus (scale + c.y) s.b)) (mulD c.y c.y - (scale - c.x))

def gain :=
  let z := mulD c.x s.b
  let η := hi c.r (minus (scale + c.e) z)
  let M := mass c s
  let k := hi c.h (scale + M)
  let a := mulU s.s c.P
  let b := costU (mulU a (mulU c.X c.X)) (energy c s)
  let m := hi s.m (complement b (mulD (scale + c.y) (scale + c.y)))
  let m := hi m (complement (mulU c.X a) (mulD (scale + c.y) (scale + M)))
  let m := hi m (mulD (complement c.R c.h) (divD (c.h - c.P) (c.h - η)))
  if Nat.blt c.P k then
    let δ := divU (scale - z) (scale - z + mulD (k - c.E) z)
    hi m (divD (complement c.R k) (scale + δ + divU (c.P - c.e) (k - c.P)))
  else m

def bill (f m : ℕ) :=
  let a := scale - mulU c.R c.X
  if a == 0 then 0 else divD (mulD f m) (scale + divU c.Y a)

def lowA (m : ℕ) :=
  let d := lo scale (bill c s.F m)
  hi s.a (s.sm + divD (mulD d (mulD c.r c.r)) s.s - s.c)

def joint (a : ℕ) :=
  let q := costU (mulU a c.p) (divD (energy c s) (mulU c.X c.X))
  hi (hi c.p a) (a + c.p - divU (2 * q) c.h)

def fee (A : ℕ) :=
  let z := mulD c.x s.b
  let d := divD (mulD A z - (scale - mulD c.y s.b)) z
  let f := minus (scale + c.e) z
  hi s.F (hi (c.H + A + mulD (hi d (f - c.R)) (divD scale c.R - scale)) (divD f c.R))

def newN (a A : ℕ) :=
  hi s.n (c.y + mulD (hi (hi a c.r) (A + c.r - c.E)) c.x - scale)

def secondBill (F m A : ℕ) :=
  divD (mulD (mulD F m) c.J) (c.J + (F - lo A c.J))

/-- Bounds passed from the gain and fee estimates to the low contacts. -/
structure High where
  m : ℕ
  a : ℕ
  F : ℕ
  n : ℕ
  B : ℕ

def high : High :=
  let m := gain c s
  let a := lowA c s m
  let A := joint c s a
  let F := fee c s A
  ⟨m, a, F, newN c s a A, hi (bill c F m) (secondBill c F m A)⟩

def High.price (h : High) := h.m * 17 / 12

end SPR.N9.WindowCalc
