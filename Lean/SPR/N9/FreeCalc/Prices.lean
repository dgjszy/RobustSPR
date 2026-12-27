import SPR.N9.FreeCalc.Head

/-!
# Simultaneous charges and two lower bounds on the mass
-/

namespace SPR.N9.FreeCalc
open Dyadic
open SingleCalc (pre post sqD sqU rootD rootU)
open WindowCalc (cap)

structure Prices where
  theta : ℕ
  V : ℕ
  Vs : ℕ
  bp : ℕ
  kp : ℕ

def mix (c e r S : ℕ) := divD (c + mulD e (scale + r)) (mulU S c + e)

def prices (v : State) (f : Range) (p : Gaps) (a : Axes) (h : Head) : Prices :=
  let theta := scale - divU (mulU p.kap p.h) p.ds
  let c := scale + p.AA + v.x
  let V := hi (hi (scale + a.rlo) (divD theta v.S))
    (lo (mix c f.e a.rlo v.S) (mix c f.E a.rlo v.S))
  let Vs := hi (hi (mulD p.s V) theta)
    (divD (c + mulD f.e (scale + a.rlo)) (c + stop f.E p.s v.Q))
  let share := lo (mulU (mulU p.B a.T) (scale + divU p.G (scale + v.q)))
    (mulU p.B a.T + post (scale - f.m - v.b) f.E (scale - f.w))
  let bp := pre
    (hi (divD (scale - divU h.X (scale + v.q)) (scale + share)) (divD v.q (scale + v.q)))
    (scale - divU (mulU h.nu v.Q) (scale + v.Q)) (scale + divD h.delta (scale + v.Q))
  let ph := if p.kd f == 0 then 0 else
    divD scale (scale + divU a.p0 (p.kd f)+
      divU (mulU a.p0 (f.N - v.x)) (mulD f.k (f.k + f.N - v.x)))
  let kp := divD (mulD bp ph) (scale - v.d)
  ⟨theta,V,Vs,bp,kp⟩


end SPR.N9.FreeCalc
