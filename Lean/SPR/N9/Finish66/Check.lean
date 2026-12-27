import SPR.N9.Finish66.Sum

/-!
# The five dimensional check including the missing reserve factor
-/
namespace SPR.N9.Finish66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

def input : Box Expr := ⟨.var 0,.var 1,.var 2,.var 3,.var 4⟩

def raw (s : Sign) := N 100000000*input.total s-N 1

def stretch (s : Sign) :=
  let h := (changeAt 0 (N 5*(.var 0 : Expr)) (N 7) (raw s)).top
  let l := (changeAt 1 (N 21*(.var 1 : Expr)) (N 25) h).top
  (changeAt 2 (.var 2) (N 2) l).top

def start (s : Sign) :=
  let e := stretch s
  match s with
  | .low => pad (pad (pad (pad (pad e 0 8) 1 12) 2 7) 3 7) 4 5
  | .high => pad (pad (pad (pad (pad e 0 9) 1 10) 2 7) 3 7) 4 5
  | .zero => pad (pad (pad (pad (pad e 0 6) 1 8) 2 7) 3 6) 4 4

def table (s : Sign) := project 5 (start s)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
theorem low : Good (table .low) :=
  Radix.sound (n := 5) (by decide +kernel)

end
end SPR.N9.Finish66
