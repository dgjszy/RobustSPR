import SPR.N9.FullCell.Tree

/-!
# Composing closed dyadic subtrees without a trusted table
-/
namespace SPR.N9.FullCell
noncomputable section

namespace Cell

/-- None denotes a cell already discharged on the path to this point. -/
def turn (c : Option Cell) (side : Bool) : Option Cell :=
  match c with
  | none => none
  | some r =>
    match r.branch with
    | none => none
    | some v => some (if side then v.cut.2 else v.cut.1)

def verified : Option Cell → Bool
  | none => true
  | some r => scan 43 r

/-- Proof trees can be checked separately. Both sides of each split are required. -/
inductive Closed : Option Cell → Prop
  | checked {c} (ok : verified c = true) : Closed c
  | both {c} (l : Closed (turn c false)) (r : Closed (turn c true)) : Closed c

def region (route : List Bool) := route.foldl turn (some initial)

end Cell
end
end SPR.N9.FullCell
