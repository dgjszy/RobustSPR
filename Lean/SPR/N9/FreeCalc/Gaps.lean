import SPR.N9.FreeCalc.Range

/-!
# Shared bounds for the two width calculations
-/

namespace SPR.N9.FreeCalc
open Dyadic
open SingleCalc (pre post sqD sqU rootD rootU)
open WindowCalc (cap)

structure Gaps where
  kap : ℕ
  h : ℕ
  AA : ℕ
  ds : ℕ
  spread : ℕ
  s : ℕ
  B : ℕ
  beta : ℕ
  Beta : ℕ
  G : ℕ
  X : ℕ

def gaps (v : State) (f : Range) : Gaps :=
  let gap := mulU (scale - f.w) v.Q
  let kap := stop f.R (scale - f.D) (lo (f.R + f.A) (3 * gap))
  let h := lo (f.E + f.A) (kap + mulU (scale - f.m) f.E)
  let AA := hi f.i (hi (scale - mulU (3 * scale - 4 * f.w) v.Q) (scale - mulU kap f.D))
  let ds := sqD AA + mulD AA v.x + sqD v.x
  let coeff := divU (scale + v.Q + AA + v.x) ds
  let spread := scale + mulU h coeff
  let s := hi (hi v.s f.t) (divD (scale - f.D) (scale - f.D + mulU f.M spread))
  let br := hi (divD (mulD f.t f.n) (mulU (scale - f.w) (scale + v.Q + f.e)))
    (divD (mulD (f.e + f.a) f.n) (mulU gap (scale + v.Q + f.e + f.a)))
  let B := lo (lo v.B (divU (scale - f.m) (scale + br))) (cap (f.I - v.x) f.e)
  let beta := mulD v.b f.e
  let Beta := lo (mulU B f.E) (f.I - v.x)
  let G := divU (mulU (f.E + f.A) (v.Q + f.A)) (scale + v.Q + f.E + f.A)
  let X := lo v.X (f.I - beta)
  ⟨kap,h,AA,ds,spread,s,B,beta,Beta,G,X⟩

def passGaps (v : State) (f : Range) (p : Gaps) : Bool :=
  Nat.ble p.s v.S && Nat.blt p.s scale && Nat.ble v.b p.B &&
  Nat.blt (p.beta + v.x) f.I && Nat.ble v.x p.X && Nat.ble f.w f.W

def Gaps.kd (p : Gaps) (f : Range) := f.k - p.X


end SPR.N9.FreeCalc
