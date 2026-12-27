import SPR.N9.FreeCalc.Axes

/-!
# Self-consistent displacement, mass and gain of the first contacts
-/

namespace SPR.N9.FreeCalc
open Dyadic
open SingleCalc (pre post sqD sqU rootD rootU)
open WindowCalc (cap)

structure Head where
  et : ℕ
  eta : ℕ
  etaU : ℕ
  X : ℕ
  u : ℕ
  nu : ℕ
  alpha : ℕ
  mass : ℕ
  delta : ℕ

def alpha0 := 866 * scale / 1000

def disc (v : State) :=
  if Nat.blt scale (2 * v.need) then
    let f := sqU (scale - v.need)
    scale - cap f (4 * (2 * v.need - scale) + 2 * f)
  else 0

def cmin (v : State) (a : Axes) :=
  hi (mulD a.pi (hi v.total (hi a.risk v.need))) (mulD a.pi (disc v))

def head (v : State) (f : Range) (p : Gaps) (a : Axes) : Head :=
  let den := mulD (mulD (scale - f.W) (scale + v.Q + f.E + f.A))
    (hi v.x ((scale - divU p.Beta f.i) / 2))
  let et := stop (mulU (post (mulU p.B f.E) a.T (v.Q + f.A)) (scale + v.Q)) den
    (stop a.rho (hi v.total a.risk) v.et)
  let etaU := lo p.X et
  let eta := v.x - (a.p0 + a.omega)
  let X := lo p.X (etaU + a.p0 + a.omega)
  let u := lo v.u (et - eta)
  let nu := scale - divD (scale - u) (scale + mulU a.omega (scale - u))
  let alpha := hi (hi alpha0 (divD (scale + mulD a.omega v.x) (scale + a.omega)))
    (hi (divD (scale + divD (v.x - (etaU + a.omega)) f.I) (scale + a.omega))
      (divD (mulD f.k f.n) (post (scale + v.Q) f.I (scale + a.omega))))
  let c := cmin v a
  let mass := if c == 0 then a.mass else
    lo a.mass (divU (scale + (divU X c - divD X f.I))
      (2 * scale + mulD eta (divD scale c + divD (2 * scale) (scale + v.Q))))
  let delta := if Nat.ble scale (2 * v.need) then
    hi v.delta (mulD (2 * v.need - scale) c + mulD v.need eta)
    else v.delta
  ⟨et,eta,etaU,X,u,nu,alpha,mass,delta⟩

def passHead (v : State) (h : Head) : Bool :=
  Nat.ble h.eta h.etaU && Nat.blt v.need h.mass && Nat.blt h.delta h.X


end SPR.N9.FreeCalc
