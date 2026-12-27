import SPR.N9.FreeCalc.Lines

/-!
# Five passes on one closed rectangle

When no finite upper bound for the tilt is available we return true.
In particular missing a bound never refutes the rectangle.
-/

namespace SPR.N9.FreeCalc
open Dyadic
open SingleCalc (pre post sqD sqU rootD rootU)
open WindowCalc (cap)

def iterate : ℕ → State → Bool
  | 0, _ => true
  | n + 1, v =>
    let f := narrow v
    let p := gaps v f
    let a := axes v f p
    let h := head v f p a
    let u := prices v f p a h
    let z := slope v f p a h u
    let ra := tilt v f p a z
    let c := budget v f p a h (height f ra)
    let rl := retain v h c
    let l := lines v f p u z ra rl
    let rh := ceiling v f p u l ra
    let g := advance v f p a h c
    ordered v && passRange v f && passGaps v f p && passAxes v f a && passHead v h &&
      (!available v f a z ||
        (passBudget h c && Nat.blt rl v.rh && passScaled v f p u l &&
          passLines v f p u l && Nat.blt rl rh &&
          iterate n (next v f p a h c g rl rh)))

def possible (c : Tile) := iterate 5 (initial c)

/-- A surviving leaf forces zero throughout the rest of the traversal. -/
def readTree : ℕ → Tile → ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, t, stream =>
    let axis := stream % 8
    let rest := stream / 8
    if axis == 0 then
      if possible t then 0 else rest
    else
      let k := readTree d (t.child axis false) rest
      readTree d (t.child axis true) k


end SPR.N9.FreeCalc
