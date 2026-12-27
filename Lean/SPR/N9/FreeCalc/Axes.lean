import SPR.N9.FreeCalc.Gaps

/-!
# Both axes using the same gap and the same product at each step
-/

namespace SPR.N9.FreeCalc
open Dyadic
open SingleCalc (pre post sqD sqU rootD rootU)
open WindowCalc (cap)

structure Axes where
  rho : ℕ
  pi : ℕ
  mass : ℕ
  risk : ℕ
  ch : ℕ
  rlo : ℕ
  T : ℕ
  p0 : ℕ
  omega : ℕ

def axes (v : State) (f : Range) (p : Gaps) : Axes :=
  let y := f.i - p.Beta
  let tax := stop (mulU p.Beta p.G) (hi v.x (y / 2))
    (lo (2 * (f.I - p.beta) / 3 + 1) (f.I - p.beta - v.x))
  let rho := lo tax ((f.I - p.beta) / 2 + 1)
  let pi := hi v.x (hi (y / 3) (y - tax))
  let ratio := hi (divD pi f.I) (scale - divU (p.Beta + tax) f.i)
  let mass := lo v.mass (scale - 2 * ratio / 5)
  let risk := divD (mulD (scale - f.W) (v.q + divD f.a f.W)) (mulU (scale + v.q) f.I)
  let ch := if p.kd f == 0 then 0 else
    divD scale (scale + divU p.h f.k + mulU (divU p.h (p.kd f))
      (scale + divU (mulU (scale - f.m) f.E) f.k))
  let rlo := hi (divD (mulD f.m ch) (scale - v.d))
    (hi (small (divD f.m (scale - v.d)) p.X f.e) (divD (scale - v.S) (mulU v.S p.spread)))
  let T := lo f.T (divU scale (scale + rlo))
  let p0 := lo p.X (lo (mulU p.kap (scale - ch)) (p.kap - mulD rlo f.e))
  let rad := divU (post p.kap p.h (f.K - v.x))
    (f.n + mulD p.kap (scale + divD f.k (f.N - v.x)))
  let omega := lo (divU p.X (scale + p.X))
    (lo (rootU rad) ((rootU (sqU p.kap + 4 * p.kap) - p.kap) / 2 + 1))
  ⟨rho,pi,mass,risk,ch,rlo,T,p0,omega⟩

def passAxes (v : State) (f : Range) (a : Axes) : Bool :=
  Nat.ble f.t a.T && Nat.blt v.need a.mass


end SPR.N9.FreeCalc
