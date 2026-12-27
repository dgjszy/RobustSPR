import SPR.N9.SingleCalc.Price

/-!
# Iteration and a finite subdivision of the seven intervals

No limiting argument is used. The state only needs to contain
every actual chart at the next step if it did so at this step.
-/

namespace SPR.N9.SingleCalc
open Dyadic

def iterate : ℕ → State → Bool
  | 0, _ => true
  | n+1, v =>
    let f := early v
    let w := fourth v f
    let l := ceiling v f w
    let p := volume v f l
    let h := charges v f w p
    let i := middle v f w h
    let q := quote v f w l p h i
    let cost := strike q
    ordered v && passEarly v f && passFourth v f w && passCeiling v f l &&
    passVolume v p && passCharges v w h && Nat.ble i h.I && Nat.blt cost w.mass &&
    iterate n (advance v f w l p h i q cost)

def possible (t : Tile) : Bool := iterate 5 (initial t)

/-- A leaf with a possible chart forces the absorbing return code zero. -/
def readTree : ℕ → Tile → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, t, stream =>
    let axis := stream % 8
    let rest := stream / 8
    if axis == 0 then
      if possible t then 0 else rest
    else
      let k := readTree d (t.child axis false) rest
      readTree d (t.child axis true) k

end SPR.N9.SingleCalc
