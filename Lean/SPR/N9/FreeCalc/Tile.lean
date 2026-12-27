import SPR.N9.SingleCalc.Radical
import SPR.N9.SingleCalc.Tile

/-!
# Seven coordinates in the order Q, T, m, S, D, ξ, b

Every cut preserves both closed halves. Capital letters in a pair
stand for upper bounds. The real variables are in FreeUnit.Chart.
-/

namespace SPR.N9.FreeCalc
open Dyadic
open SingleCalc (pre post sqD sqU rootD rootU)
open WindowCalc (cap)

structure Tile where
  q : ℕ
  Q : ℕ
  t : ℕ
  T : ℕ
  m : ℕ
  M : ℕ
  s : ℕ
  S : ℕ
  d : ℕ
  D : ℕ
  x : ℕ
  X : ℕ
  b : ℕ
  B : ℕ

def start : Tile :=
  ⟨0, 15 * scale / 2, 0, scale, 0, scale, 0, scale, 0, scale, 0, scale, 0, scale⟩

def Tile.child (c : Tile) (i : ℕ) (right : Bool) : Tile :=
  if i == 1 then
    let t := WindowCalc.Tile.cut right c.q c.Q
    { c with q := t.1, Q := t.2 }
  else if i == 2 then
    let t := WindowCalc.Tile.cut right c.t c.T
    { c with t := t.1, T := t.2 }
  else if i == 3 then
    let t := WindowCalc.Tile.cut right c.m c.M
    { c with m := t.1, M := t.2 }
  else if i == 4 then
    let t := WindowCalc.Tile.cut right c.s c.S
    { c with s := t.1, S := t.2 }
  else if i == 5 then
    let t := WindowCalc.Tile.cut right c.d c.D
    { c with d := t.1, D := t.2 }
  else if i == 6 then
    let t := WindowCalc.Tile.cut right c.x c.X
    { c with x := t.1, X := t.2 }
  else
    let t := WindowCalc.Tile.cut right c.b c.B
    { c with b := t.1, B := t.2 }

structure State extends Tile where
  a : ℕ
  A : ℕ
  u : ℕ
  et : ℕ
  need : ℕ
  mass : ℕ
  delta : ℕ
  total : ℕ
  rl : ℕ
  rh : ℕ

def small (a b c : ℕ) := if c == 0 then 0 else a - divU b c
def stop (a b c : ℕ) := if b == 0 then c else lo c (divU a b)
def three := 3 * scale / 4
def initial (c : Tile) : State :=
  ⟨c,0,three,scale,2 * scale,0,scale,0,0,0,scale⟩

def ordered (v : State) : Bool :=
  Nat.blt 0 v.Q && Nat.blt 0 v.S && Nat.blt 0 v.T && Nat.blt 0 v.M &&
  Nat.blt 0 v.X && Nat.blt 0 v.B && Nat.blt 0 v.D && Nat.blt v.t scale &&
  Nat.blt v.m scale && Nat.blt v.s scale && Nat.blt v.d scale &&
  Nat.blt v.x scale && Nat.blt v.b scale && Nat.blt v.a three


end SPR.N9.FreeCalc
