import SPR.N9.RiseCover.Recipe

/-!
# Three-coordinate bisection using only the closed rational formulas

A half-open interval convention assigns an equality at a midpoint
to the right child. The split rule only affects cost.
-/

namespace SPR.N9.RiseCover

abbrev Tile := Cell ℚ

/-- Entire parameter range used in the central case. -/
def start : Tile := ⟨1/4, 3/4, 0, 3/4, 0, 1⟩

def cutP (b : Tile) : Tile × Tile :=
  let c := (b.p + b.P) / 2
  ({b with P := c}, {b with p := c})

def cutD (b : Tile) : Tile × Tile :=
  let c := (b.d + b.D) / 2
  ({b with D := c}, {b with d := c})

def cutX (b : Tile) : Tile × Tile :=
  let c := (b.u + b.X) / 2
  ({b with X := c}, {b with u := c})

def bisect (b : Tile) : Tile × Tile :=
  if max (b.D - b.d) (b.X - b.u) ≤ 2 * (b.P - b.p) then cutP b
  else if b.X - b.u ≤ b.D - b.d then cutD b else cutX b

/-- A failure to certify either child returns false. -/
def check : ℕ → Tile → Bool
  | 0, b => b.clip.pass
  | k + 1, b => b.clip.pass || (check k (bisect b).1 && check k (bisect b).2)

end SPR.N9.RiseCover
