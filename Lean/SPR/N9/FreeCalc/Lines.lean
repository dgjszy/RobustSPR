import SPR.N9.FreeCalc.Advance

/-!
# The sixth mark with and without division by the lower bound on S
-/

namespace SPR.N9.FreeCalc
open Dyadic
open SingleCalc (pre post sqD sqU rootD rootU)
open WindowCalc (cap)

structure Lines where
  due : ℕ
  charge : ℕ
  X0 : ℕ
  Y : ℕ
  YS : ℕ
  H : ℕ

def lines (v : State) (f : Range) (p : Gaps) (u : Prices) (z : Slope) (ra rl : ℕ) : Lines :=
  let H := height f ra
  let due := mulD (mulD (scale + gain rl) u.bp) (scale - f.W)
  let charge := pre (scale + mulD (gain rl) (scale - f.W)) u.kp (scale - mulU f.M ra)
  let X0 := lo scale (f.M + p.B)
  let Y := scale + mulU (divU z.plus p.s) (H - p.s) - mulD (divD z.minus v.S) (scale - v.S)
  let YS := v.S + mulU z.plus (H - p.s) - mulD z.minus (scale - v.S)
  ⟨due,charge,X0,Y,YS,H⟩

def scaled (v : State) (f : Range) (p : Gaps) (l : Lines) (C : ℕ) :=
  mulU (scale - mulD C p.s) l.YS + post C v.S (l.H - f.t)

def passScaled (v : State) (f : Range) (p : Gaps) (u : Prices) (l : Lines) :=
  Nat.blt (mulD p.s l.due + mulD l.charge u.Vs)
    (hi (scaled v f p l (f.m + v.b)) (scaled v f p l scale))

def line (f : Range) (p : Gaps) (l : Lines) (C : ℕ) :=
  mulU (scale - mulD C p.s) l.Y + mulU C (l.H - f.t)

def left (u : Prices) (l : Lines) (C : ℕ) :=
  l.due + mulD l.charge (u.V + mulD u.theta (C - l.X0))

def passAt (f : Range) (p : Gaps) (u : Prices) (l : Lines) (C : ℕ) :=
  Nat.blt (left u l C) (line f p l C)

def passLines (v : State) (f : Range) (p : Gaps) (u : Prices) (l : Lines) :=
  (p.s == 0) || passAt f p u l (f.m + v.b) || passAt f p u l l.X0 || passAt f p u l scale

def ceiling (v : State) (f : Range) (p : Gaps) (u : Prices) (l : Lines) (ra : ℕ) :=
  if p.s == 0 then v.rh else
    let limit := hi (line f p l (f.m + v.b)) (line f p l scale)
    let first := mulD u.bp (scale - f.W)
    let second := pre u.kp u.V (scale - mulU f.M ra)
    let den := limit - mulU f.W second
    lo v.rh (cap (limit - (first + second)) den)


end SPR.N9.FreeCalc
