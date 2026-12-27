import SPR.N9.FreeCalc.Slope

/-!
# Pay the seventh mark at both ends of the interval for m
-/

namespace SPR.N9.FreeCalc
open Dyadic
open SingleCalc (pre post sqD sqU rootD rootU)
open WindowCalc (cap)

def den (v : State) (a : Axes) (z : Slope) (j : ℕ) :=
  mulD (z.gs + z.minus - z.plus) (scale - j) + mulD z.gs (divD (mulD j a.ch) (scale - v.d))

def num (v : State) (p : Gaps) (z : Slope) (j : ℕ) :=
  let credit := mulD j z.paid
  (mulU v.S (scale - credit) + mulU z.plus (scale - p.s)) -
    (mulD p.s (credit - scale) + mulD z.minus (scale - v.S))

def quoted (v : State) (f : Range) (a : Axes) (z : Slope) :=
  Nat.blt z.plus (z.gs + z.minus) && Nat.blt 0 (den v a z f.m) && Nat.blt 0 (den v a z f.M)

def available (v : State) (f : Range) (a : Axes) (z : Slope) :=
  Nat.blt 0 f.m || quoted v f a z

def tilt (v : State) (f : Range) (p : Gaps) (a : Axes) (z : Slope) :=
  if quoted v f a z then
    let lower := divU (num v p z f.m) (den v a z f.m)
    let upper := divU (num v p z f.M) (den v a z f.M)
    stop scale f.m (hi lower upper)
  else divU scale f.m

def height (f : Range) (ra : ℕ) := scale + mulU (scale - f.m) ra


end SPR.N9.FreeCalc
