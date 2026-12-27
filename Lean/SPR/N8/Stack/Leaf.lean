import SPR.N8.Certificate.Grid

/-!
# Four compact coordinates for three adjacent pairs

The fourth coordinate is H/(P*−1). The two monotone tangent tests
use the upper endpoint of the unobserved contact separation.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

def initial : Cell
  | 0 => ⟨1,8,8⟩
  | _ => ⟨0,1,1⟩

def valid (b : Cell) := decide (0 < (b 0).d ∧ 0 < (b 1).d ∧ 0 < (b 2).d ∧ 0 < (b 3).d)
def vl (b : Cell) := 1/(b 0).hi-1
def vh (b : Cell) := 1/(b 0).lo-1
def rl (b : Cell) := (b 1).lo^2*vl b
def rh (b : Cell) := (b 1).hi^2*vh b
def ql (b : Cell) := (b 2).lo*rl b
def qh (b : Cell) := (b 2).hi*rh b
def bl (b : Cell) := 1-1/(1+ql b)
def bh (b : Cell) := (((1-1/(1+qh b)).upper (b 0).hi).upper (1-(b 0).lo)).upper (1/2)
def mh (b : Cell) := 1-(1-(b 0).hi)*(1-(b 1).hi^2)/(1+qh b)
def zh (b : Cell) := (b 3).hi*(b 2).hi
def yh (b : Cell) := (b 3).hi*(1-(b 2).lo)
def pl (b : Cell) := (b 1).lo/(1+(1-(b 1).lo)*zh b)
def gh (b : Cell) := (1-pl b)^2-pl b^2*(1-yh b)
def eh (b : Cell) := ((mh b).upper (zh b/(1-(b 3).hi*(1-(b 2).hi))))*gh b
def ah (b : Cell) := (eh b).upper (2*bh b)
def total (b : Cell) (x : Fr) := 2*((b 0).hi+bh b)+x

/-- Second and higher elementary symmetric terms of the five rates. -/
def tangent (a b c s : Fr) :=
  let h := 1-s
  let p := 2*(a+b)+c
  let e := a^2+4*a*b+b^2+2*(a+b)*c
  let f := 2*a*b*(a+b)+(a^2+4*a*b+b^2)*c
  let g := (a*b)^2+2*a*b*(a+b)*c
  let v := e*s^3+f*h*s^2+g*h^2*s+(a*b)^2*c*h^3
  (p.valid 1 || ((p - 1) * (p * s ^ 4 + h * v)).valid (s * v))

def support (b : Cell) (x : Fr) :=
  decide (0 < (b 2).lo.n) && (b 2).lo.valid 1 &&
    tangent (b 0).hi (bh b) x (b 2).lo

def lower (b : Cell) : Fr := if support b (ah b/2) then ah b/2 else 0
def gap (b : Cell) := (eh b-lower b)/(1+(1/(b 2).hi-1)*lower b)
def inner (b : Cell) :=
  let i := (qh b*(1-(b 0).lo+gap b)+rh b*(1-(b 2).lo)*gap b)/((b 0).lo-gap b)
  let j := 4*(b 2).hi*(vh b/(1+(1-yh b)/2))^2
  (i.upper j).upper 1

def delta (b : Cell) := yh b*gh b
def part (b : Cell) := rh b*(1-(b 2).lo)/(1-delta b)
def limit (b : Cell) := rh b+delta b*part b
def radius (b : Cell) := vh b*((b 2).hi+1/(b 3).lo)

def width (b : Cell) :=
  let i := inner b
  let w := radius b
  ((w - ql b) * (w + i)).valid (2 * (1 - i) * (1 + ql b)+
    (if decide (0 < (part b).d) then (1 - i - part b) ^ 2 else 0))

/-- The peak position lies three fifths of the way from the bound on I/F to 1. -/
def peak (b : Cell) :=
  let i := inner b
  let w := radius b
  let t := i+(1-i)*(3/5)
  let r := if (2*rh b).valid (w+ql b) then rl b else ql b
  let c := if decide (0 < w.d) then (w-r)/(w+t) else 1
  i.valid 1 && (part b * (1 + limit b) * (i + limit b) * c).valid ((1 - t) * (t - i) * (t + ql b))

def ok (i : ℕ) (b : Cell) := valid b && match i with
  | 4 => ((b 0).hi+2*bh b).valid (1/2)
  | 5 => (b 0).hi.valid (bl b)
  | 6 => (mh b*(1-(b 3).lo)).valid ((b 3).lo*(b 2).lo*(1-mh b))
  | 7 => (gh b).valid 0
  | 8 => (total b (ah b)).valid 1
  | 9 => support b (ah b)
  | 10 => width b
  | 11 => peak b
  | _ => false

end Test

end
end SPR.N8.Stack
