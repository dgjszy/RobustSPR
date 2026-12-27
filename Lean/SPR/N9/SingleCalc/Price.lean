import SPR.N9.SingleCalc.Quote

/-!
# Sharp lower bound for the sum of the two bills

For fixed Z the variable part is z·w + g·b/(b+w) for w ≥ a.
The boundary test compares unrounded natural products at a common
scale. For variable Z only the lower endpoint and the crossing of
the two floors for the first bill are needed.
-/

namespace SPR.N9.SingleCalc
open Dyadic

def price (B z room a b : ℕ) :=
  let u := mulD B (scale - room)
  let g := mulD B room
  if b == 0 then u + mulD a z
  else if Nat.ble (scale * g * b) (z * (b + a)^2) then
    u + mulD a z + divD (mulD g b) (b + a)
  else
    u + (2 * rootD (pre g b z) - mulU b z)

def strike (q : Quote) :=
  let v := hi q.first (mulD q.second (scale - q.z))
  let one := price v q.z q.room q.a q.b
  if Nat.blt q.first q.second then
    let za := hi q.z (inc q.first q.second)
    lo one (price q.first za q.room q.a q.b)
  else one

def advance (v : State) (f : Early) (w : Fourth) (l : Ceiling) (p : Volume)
    (h : Charges) (i : ℕ) (q : Quote) (cost : ℕ) : State :=
  let M := lo v.M (WindowCalc.cap w.mass q.a)
  let num := mulD f.c cost
  let low := hi v.q (divD num (mulU f.G v.P))
  let t := hi v.p (divD num (mulU f.G w.Q))
  let I := lo h.I (v.x + WindowCalc.cap (mulU (l.T - v.x) w.mass) (mulD q.prod q.z))
  ⟨⟨t, v.P, f.e, v.E, v.u, w.U, w.s, f.S, v.x, f.X, i, I, p.m, M⟩,
    low, w.Q, h.h, p.K, q.z, q.extra⟩

end SPR.N9.SingleCalc
