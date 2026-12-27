import SPR.N9.SingleCalc.Early

/-!
# Two bounds on the true odd pole

For each upper cutoff on u, use either u beyond that cutoff or the
fourth-contact estimate in the bounded range. The unrestricted alternative
uses no finite approximation to infinity.
-/

namespace SPR.N9.SingleCalc
open Dyadic

open WindowCalc (cap)

def bend (t d : ℕ) :=
  let a := divD scale t
  a + divD d (a + d)

/-- Estimates on (s−1)/(u−1) and 1/u. -/
structure Limit where
  rat : ℕ
  T : ℕ

def limit (v : State) (f : Early) (w : Fourth) (k N om al rl tl : ℕ) : Limit :=
  let one := mulD (scale - k) (scale - N)
  let frac := divD (pre (divD v.u (scale + v.u)) w.fac one) (mulU f.S (scale + om))
  let rat := hi rl (cap (mulU (post (scale - f.a) (scale + w.U) f.S)
    (mulU (scale + om) (scale - frac))) (pre w.fac one (scale + al)))
  ⟨rat, hi tl (cap (scale - frac) (scale + mulD frac al))⟩

structure Ceiling where
  rat : ℕ
  T : ℕ
  k : ℕ
  N : ℕ
  den : ℕ

def ceiling (v : State) (f : Early) (w : Fourth) : Ceiling :=
  let t := lo f.I (divU scale f.g)
  let k := lo (lo scale (mulU f.X (scale - v.K)))
    (lo (divU w.tau (w.tau + v.d)) (divU scale (bend t v.d)))
  let N := lo k (mulU f.X (scale - v.m))
  let den := scale + lo (divU (f.G - v.e) (2 * f.G))
    (divU (f.G - v.e) (f.G + hi f.g (divD scale f.I) - v.e))
  let first := limit v f w k N (f.G - v.e) 0 0 0
  let second := limit v f w k N
    (divU (mulU (f.G - v.e) (2 * scale - v.e)) (f.G + 2 * scale - v.e))
    (divD v.d (2 * scale + v.d)) (f.G - scale) (scale / 2)
  let T := lo t (lo first.T second.T)
  let b := lo k (divU scale (bend T v.d))
  ⟨lo first.rat second.rat, T, b, lo N b, den⟩

def passCeiling (v : State) (f : Early) (l : Ceiling) :=
  Nat.blt v.x l.T && Nat.ble f.n l.N

end SPR.N9.SingleCalc
