import SPR.N8.Bounds566.Tree

/-!
# Indexing the closed subtrees by their paths
-/

namespace SPR.N8.Atlas566

noncomputable section

open Bounds566

/-- The numbers 0 through 6 specify left children. Adding 7 selects
the other child at the same midpoint. -/
def move (b : Cell) (i : Nat) : Cell :=
  if i < 7 then b.left i else b.right (i - 7)

/-- The first cut splits the original cube. Each subsequent edge
starts with one contraction. Paths are stored in reverse order. -/
def route : List Nat → Cell
  | [] => initial
  | [i] => move initial i
  | i :: j :: js => move (route (j :: js)).step i

/-- The low byte is the next node of a tree. An extra leading 1
marks its end. The most significant limb can be shorter. -/
def stream (chunks : List Nat) : Nat :=
  chunks.foldr (fun a n => a + (n <<< 320)) 0

end
end SPR.N8.Atlas566
