import SPR.N9.Menu66.Form

/-!
# Mixed-radix checks for the two price functions
-/
namespace SPR.N9.Menu66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

def source (big high j : Bool) :=
  (chart big high (.var 0 : Expr) (.var 1) (.var 2) (.var 3)).main j

def stretched (big high j : Bool) :=
  let x : Expr := .var 0
  let q := if big then N 1+x else x
  (changeAt 0 q (N 2) (source big high j)).top

def proof (big high j : Bool) := project 4 (stretched big high j)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
-- Full expansion at the more expensive endpoint.
theorem top : Good (proof false true true) :=
  Radix.sound (n := 4) (by decide +kernel)

end
end SPR.N9.Menu66
