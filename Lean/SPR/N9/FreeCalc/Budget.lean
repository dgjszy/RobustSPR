import SPR.N9.FreeCalc.Tilt

/-!
# Three lower estimates of the same head cost
-/

namespace SPR.N9.FreeCalc
open Dyadic
open SingleCalc (pre post sqD sqU rootD rootU)
open WindowCalc (cap)

def span (S t : ℕ) := scale - t + divD (mulD t (scale - S)) S

structure Budget where
  jm : ℕ
  base : ℕ
  seed : ℕ
  hc : ℕ
  pr : ℕ
  err : ℕ
  need : ℕ

def budget (v : State) (f : Range) (p : Gaps) (a : Axes) (h : Head) (H : ℕ) : Budget :=
  let jm := lo (lo scale ((5 * scale + 6 * a.T) / 11 + 1)) (cap a.T p.s)
  let dist := lo (span v.S f.t) (span v.S a.T)
  let fee := scale + divD dist (mulU jm (scale + mulU v.Q (jm + dist)))
  let fee2 := scale + divD (divD f.t v.S - jm) (mulU jm (scale + v.Q))
  let base := mulD h.alpha (divD f.e (f.e + H))
  let beam := hi (divD f.t jm) p.s
  let seed := mulD h.alpha (divD (f.e + beam) (f.e + H))
  let hc := hi (hi (pre h.alpha (divD f.r f.k) fee) (mulD base fee))
    (hi (divD (mulD v.q seed) (v.q + v.rh))
      (mulD base (divD (v.Q + divD scale jm) (v.Q + v.rh))))
  let pr := mulD a.risk fee2
  let err := divD hc h.mass + pr
  let need := hi v.need (divD hc (scale - pr))
  ⟨jm,base,seed,hc,pr,err,need⟩

def passBudget (h : Head) (c : Budget) :=
  Nat.blt c.err scale && Nat.blt c.need h.mass

def retain (v : State) (h : Head) (c : Budget) :=
  let rp := mulU h.mass (scale - c.pr)
  hi v.rl (hi (mulD v.q (divD c.seed rp - scale))
    (divD (mulD c.base (v.q + divD scale c.jm)) rp - v.Q))


end SPR.N9.FreeCalc
