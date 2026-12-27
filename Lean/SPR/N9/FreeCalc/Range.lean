import SPR.N9.FreeCalc.Tile

/-!
# Lengths K, E, κ and the two short contacts
-/

namespace SPR.N9.FreeCalc
open Dyadic
open SingleCalc (pre post sqD sqU rootD rootU)
open WindowCalc (cap)

structure Range where
  m : ℕ
  M : ℕ
  t : ℕ
  T : ℕ
  e : ℕ
  E : ℕ
  w : ℕ
  W : ℕ
  r : ℕ
  R : ℕ
  a : ℕ
  A : ℕ
  D : ℕ

def narrow (v : State) : Range :=
  let M := lo (lo v.M (scale - v.b)) (cap three v.t)
  let T := lo (lo v.T v.S) (cap three v.m)
  let t := hi (hi v.t (divD v.a M))
    (hi (divD (v.q - 5 * scale) (6 * scale + 12 * v.q)) (divD (mulD v.s v.q) (scale + 2 * v.q)))
  let m := hi v.m (divD v.a T)
  let e := mulD t v.q
  let E := mulU T v.Q
  let w := mulD t m
  let W := lo three (mulU T M)
  let r := mulD m e
  let R := lo (mulU M E) (3 * scale / 2 - 2 * v.a)
  let A := lo (lo v.A W) (lo (scale - (v.x + mulD v.b e)) ((3 * scale / 2 - r) / 2 + 1))
  let D := lo (lo v.D (divU scale (scale + v.q)))
    (lo (scale - divD w (3 * (scale - w))) (cap A (r + A)))
  let a := hi v.a (divD (mulD r v.d) (scale - v.d))
  ⟨m,M,t,T,e,E,w,W,r,R,a,A,D⟩

def passRange (v : State) (f : Range) : Bool :=
  Nat.blt f.t v.S && Nat.ble f.t f.T && Nat.ble f.m f.M && Nat.blt (f.m + v.b) scale &&
  Nat.blt f.w three && Nat.blt v.a f.W && Nat.ble v.d f.D && Nat.blt f.a f.A && Nat.ble f.r f.R

def Range.i (f : Range) := scale - f.A
def Range.I (f : Range) := scale - f.a
def Range.k (f : Range) := scale + f.r
def Range.K (f : Range) := scale + f.R
def Range.n (f : Range) := scale + f.e
def Range.N (f : Range) := scale + f.E


end SPR.N9.FreeCalc
