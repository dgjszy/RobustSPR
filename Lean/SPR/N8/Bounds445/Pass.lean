import SPR.N8.Bounds445.CostPass

/-!
# A complete contraction preserves a common reference point
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

namespace Cell

variable (b : Cell)

def atPoints (f : Nat → Nat) (op : Nat → Nat → Nat) (a : Nat) :=
  op (op (op (f (unit/16)) (f (unit/8))) (op (f (5*unit/16)) (f (unit/2))))
    (op (f (3*unit/4)) a)

def windows : Cell :=
  { b with
    K := atPoints b.kUpper min b.K
    X := atPoints b.xUpper min b.X
    l := atPoints b.lLower max b.l }

/-- The failure marker is reachable only under a contradictory price. -/
def prices : Cell :=
  if b.base == 0 then b
  else if b.firstCost > b.money then { b with x := 2*unit, X := unit }
  else
    { b.secondCost with
      b := max b.b (max (quot (down b.firstCost b.ml) b.roof) (quot b.firstCost b.roof-b.T)) }

def pass := b.order.ratios.times.first.third.chord.project.terminal

def step : Cell := b.pass.windows.prices

end Cell

end
end SPR.N8.Bounds445
