import SPR.N9.SingleCalc.Radical

/-!
# Seven independent split axes for the normalized chart

In order the variables are a/η, η, o, σ, 1/x, 1/i and M. Upper
bounds have capital letters. The variable u in this file tracks o,
whereas the true pole called u in SingleScale is bounded via T.
-/

namespace SPR.N9.SingleCalc
open Dyadic

/-- Closed intervals, with both children allowed to include the cut. -/
structure Tile where
  p : ℕ
  P : ℕ
  e : ℕ
  E : ℕ
  u : ℕ
  U : ℕ
  s : ℕ
  S : ℕ
  x : ℕ
  X : ℕ
  i : ℕ
  I : ℕ
  m : ℕ
  M : ℕ

def start : Tile := ⟨0, scale, 0, scale, 0, 2 * scale, 0, scale, 0, scale, 0, scale,
  0, scale⟩

namespace Tile
variable (c : Tile)

def child (j : ℕ) (right : Bool) : Tile :=
  if j == 1 then
    let v := WindowCalc.Tile.cut right c.p c.P
    { c with p := v.1, P := v.2 }
  else if j == 2 then
    let v := WindowCalc.Tile.cut right c.e c.E
    { c with e := v.1, E := v.2 }
  else if j == 3 then
    let v := WindowCalc.Tile.cut right c.u c.U
    { c with u := v.1, U := v.2 }
  else if j == 4 then
    let v := WindowCalc.Tile.cut right c.s c.S
    { c with s := v.1, S := v.2 }
  else if j == 5 then
    let v := WindowCalc.Tile.cut right c.x c.X
    { c with x := v.1, X := v.2 }
  else if j == 6 then
    let v := WindowCalc.Tile.cut right c.i c.I
    { c with i := v.1, I := v.2 }
  else
    let v := WindowCalc.Tile.cut right c.m c.M
    { c with m := v.1, M := v.2 }

end Tile

/-- Other information carried between steps. The extra term is a lower
bound for D−X, h and K are lower bounds for H and K. -/
structure State extends Tile where
  q : ℕ
  Q : ℕ
  h : ℕ
  K : ℕ
  z : ℕ
  extra : ℕ

def initial (t : Tile) : State := ⟨t, 0, scale / 2, 0, 0, 0, 0⟩

def sqD (x : ℕ) := mulD x x
def sqU (x : ℕ) := mulU x x
def pre (a b c : ℕ) := mulD (mulD a b) c
def post (a b c : ℕ) := mulU (mulU a b) c
def compD (a b : ℕ) := scale - mulU a b
def compU (a b : ℕ) := scale - mulD a b
def inc (a b : ℕ) := scale - WindowCalc.cap a b
def State.d (v : State) := scale - v.E

/-- Only conditions forced by a real point of the enclosed chart. -/
def ordered (v : State) : Bool :=
  Nat.ble v.p v.P && Nat.ble v.e v.E && Nat.ble v.u v.U && Nat.ble v.s v.S &&
  Nat.ble v.i v.I && Nat.ble v.m v.M && Nat.ble v.q v.Q &&
  Nat.blt v.z scale && Nat.blt v.x scale && Nat.blt v.e scale && Nat.blt v.p scale &&
  Nat.blt v.i scale && Nat.blt v.m scale && Nat.blt v.s scale &&
  Nat.blt 0 v.S && Nat.blt 0 v.I && Nat.blt 0 v.P && Nat.blt 0 v.X &&
  Nat.blt 0 v.M && Nat.blt 0 v.Q && Nat.blt 0 v.U && Nat.blt 0 v.E

end SPR.N9.SingleCalc
