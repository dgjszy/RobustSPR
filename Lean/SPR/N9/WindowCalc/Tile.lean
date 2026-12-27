import SPR.N9.Dyadic.Cost

/-!
# Five coordinate intervals and directed operations

The lower faces are open. The split point always belongs to the left
child. The only coordinates split are P, R, e, x, y in this order.
-/

namespace SPR.N9.WindowCalc
open Dyadic

/-- The parameter rectangle before or after tightening by order. -/
structure Tile where
  p : ℕ
  P : ℕ
  r : ℕ
  R : ℕ
  e : ℕ
  E : ℕ
  x : ℕ
  X : ℕ
  y : ℕ
  Y : ℕ

def start : Tile := ⟨0, scale, 0, scale / 2, 0, scale, 0, scale, 0, 2 * scale⟩

namespace Tile
variable (c : Tile)

/-- Choose which half of an interval to keep. -/
def cut (right : Bool) (a b : ℕ) : ℕ × ℕ :=
  let mid := (a + b) / 2
  if right then (mid, b) else (a, mid)

/-- Unused axis codes are harmless, since they also produce a complete split. -/
def child (i : ℕ) (right : Bool) : Tile :=
  if i == 1 then
    let t := cut right c.p c.P
    { c with p := t.1, P := t.2 }
  else if i == 2 then
    let t := cut right c.r c.R
    { c with r := t.1, R := t.2 }
  else if i == 3 then
    let t := cut right c.e c.E
    { c with e := t.1, E := t.2 }
  else if i == 4 then
    let t := cut right c.x c.X
    { c with x := t.1, X := t.2 }
  else
    let t := cut right c.y c.Y
    { c with y := t.1, Y := t.2 }

def trim : Tile :=
  let p := hi (hi c.p c.r) c.e
  let P := lo c.P (scale - c.r)
  let E := lo c.E P
  ⟨p, P, c.r, lo (lo c.R (scale - p)) E, hi c.e c.r, E, c.x, c.X, c.y, c.Y⟩

def ordered : Bool :=
  Nat.blt c.r c.R && Nat.blt c.p c.P && Nat.blt c.e c.E

def d := scale - mulU c.E c.X
def D := scale - mulD c.e c.x
def gap := scale - (c.P + c.R)
def l := divD scale c.X
def h := divD (scale + c.y) c.X
def H := divD c.y c.X
def J := c.l - c.R
def baseN := hi (divD (mulD c.p c.r) (scale - (c.p + c.r))) (c.l - scale + c.gap)

end Tile

/-- Downward bound on the positive part of a minus one over b. -/
def minus (a b : ℕ) := divD (mulD a b - scale) b

def share (a b : ℕ) := divD a (a + b)

/-- Upper bound for a ratio that is also known to be at most one. -/
def cap (a b : ℕ) := if b == 0 then scale else lo scale (divU a b)

/-- A state contains only the quantities carried to the next iteration.
The fields s and c are upper bounds, sm is a lower bound. -/
structure State where
  n : ℕ
  b : ℕ
  m : ℕ
  F : ℕ
  a : ℕ
  sm : ℕ
  c : ℕ
  w : ℕ
  t : ℕ
  g : ℕ
  s : ℕ
  T : ℕ

def initial (c : Tile) : State :=
  let n := hi (mulD (c.p + c.r + c.baseN) c.x - scale) (c.y + mulD c.r c.x - scale)
  let a := c.e - c.R
  let F := hi (c.H + c.p) (hi (scale + a + (scale - c.P) / 2)
    (hi (scale + 2 * a + (scale - c.P) / 4)
      (divD (divD (mulD (scale + c.e) c.x - (scale + c.Y)) c.x) c.R)))
  ⟨n, share c.y (scale - c.x), scale / 3, F, 0, c.p, c.P, scale, 0, 0, scale, scale⟩

end SPR.N9.WindowCalc
