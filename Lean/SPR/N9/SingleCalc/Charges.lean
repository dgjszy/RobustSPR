import SPR.N9.SingleCalc.Volume

/-!
# Early charges and heads of the late product

With j and m lower bounds for J and M, use the smaller quadratic
root directly as a bound on H. This form avoids division by m.
-/

namespace SPR.N9.SingleCalc
open Dyadic

open WindowCalc (cap)

def head (v : State) (f : Early) (h : ℕ) :=
  let y := mulU f.X (scale - h)
  mulD (compD f.C y) (compD v.E y)

def raised (p : Volume) (r : ℕ) :=
  if r == 0 then p.h else
    let num := 4 * mulU (mulU p.j p.m) (mulU (scale - p.j) (scale - p.m))
    let rad := sqU (p.j - p.m + (p.m - p.j)) + divU num r
    hi p.h (divD (2 * mulD p.j p.m) (p.j + p.m + rootU rad))

structure Charges where
  price : ℕ
  I : ℕ
  h : ℕ
  premium : ℕ

def charges (v : State) (f : Early) (w : Fourth) (p : Volume) : Charges :=
  let rise := scale + divD (pre f.b v.x p.h) (compU f.b v.x)
  let price := pre (sqD (rootD (f.g - f.C) + rootD (scale - f.C)))
    (scale - lo w.Q (cap w.R f.b)) rise
  let one := lo f.I (cap w.mass price)
  let two := cap (2 * mulU (post w.Q f.G (f.G - f.a)) (compU f.g f.n))
    (mulD (pre f.c v.e (f.b - w.R)) rise)
  let h := raised p (head v f p.h)
  let r := rootD (head v f h)
  ⟨price, lo one two, h, divD (4 * r) (sqU (scale + r))⟩

def passCharges (v : State) (w : Fourth) (h : Charges) :=
  Nat.blt (mulD v.i h.price) w.mass && Nat.ble v.i h.I

end SPR.N9.SingleCalc
