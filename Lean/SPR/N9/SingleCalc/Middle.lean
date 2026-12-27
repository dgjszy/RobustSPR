import SPR.N9.SingleCalc.Charges

/-!
# Interior frequencies for the first-contact comparison

The test point is G + step. If it is already past i, the bound on 1/i
holds by order. An unresolved small denominator gives only zero.
-/

namespace SPR.N9.SingleCalc
open Dyadic

def fee (v : State) (f : Early) (w : Fourth) (h : Charges) (step : ℕ) :=
  let t := f.G + step
  if Nat.ble scale (mulD t (hi f.n (v.x + v.extra))) then divD scale t
  else
    let den := compD t (mulU v.x (scale - h.h))
    if den == 0 then 0
    else
      let y := divD f.n (compU t f.n)
      let boost := mulD y (2 * scale + mulD (t - scale) y)
      let rate := divU (t + scale - v.e - mulD v.d boost) t
      let cost := divU (mulU rate (compU t (v.x + v.extra))) den
      let paid := inc (mulU (post w.mass cost (t - f.c)) (t - scale))
        (mulD (t - w.R) step)
      divD paid t

def middle (v : State) (f : Early) (w : Fourth) (h : Charges) :=
  let test := fee v f w h
  hi (hi (hi v.i (test (scale / 25))) (test (21 * scale / 200)))
    (hi (hi (test (11 * scale / 50)) (test (scale / 2))) (test scale))

end SPR.N9.SingleCalc
