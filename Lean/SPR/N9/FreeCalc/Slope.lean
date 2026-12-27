import SPR.N9.FreeCalc.Prices

/-!
# Directed loss, gain and signed secant calculations
-/

namespace SPR.N9.FreeCalc
open Dyadic
open SingleCalc (pre post sqD sqU rootD rootU)
open WindowCalc (cap)

def eps (v : State) (h : Head) (rt pr : ℕ) :=
  let bend0 := cap (h.X - h.delta) (scale + v.q - h.X)
  let mult := sqD (sqD (scale + rootD rt))
  let bend1 := cap (h.X - h.delta) (mulD v.q mult)
  let shift := cap (mulU h.nu v.Q) (mulD (scale + v.Q) (scale + mulD pr (scale - h.nu)))
  lo scale (lo bend0 bend1 + shift)

def gain (z : ℕ) := divD z (scale - z)

structure Slope where
  plus : ℕ
  minus : ℕ
  gs : ℕ
  paid : ℕ

def slope (v : State) (f : Range) (p : Gaps) (a : Axes) (h : Head) (u : Prices) : Slope :=
  let ratio := divD f.t v.S
  let df := eps v h ratio (divD f.e v.S)
  let dy := eps v h f.t f.e
  let skew := divU (mulU f.M f.D) (scale - f.D)
  let ell := if Nat.blt f.D scale then
    divD v.b (mulU (scale + mulU a.T (v.b + skew)) (scale + mulU v.S skew))
    else 0
  let factor := scale - mulU df (scale - ratio)
  let amp := hi u.Vs (divD (mulD (u.V - scale) p.s) (scale - p.s))
  let gs := pre amp (divD scale (scale - f.t) - dy) (scale + mulD ell (p.s - a.T))
  let neg := mulD factor (mulD ell p.s + gain v.rl)
  let paid := mulD (scale + gain v.rl) u.bp
  ⟨df - neg,neg - df,gs,paid⟩


end SPR.N9.FreeCalc
