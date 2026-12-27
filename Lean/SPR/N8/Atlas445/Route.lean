import SPR.N8.Bounds445.Tree

/-!
# Indexing the closed subtrees by their paths
-/

namespace SPR.N8.Atlas445

noncomputable section

open Bounds445

/-- The numbers 0 through 6 specify left children. Adding 7 selects
the other child at the same midpoint. -/
def move (b : Cell) (i : Nat) : Cell :=
  if i < 7 then b.left i else b.right (i - 7)

/-- The first cut splits the original cube. Each subsequent edge
starts with one contraction. Paths are stored in reverse order. -/
def route (pos : Bool) : List Nat → Cell
  | [] => initial pos
  | [i] => move (initial pos) i
  | i :: j :: js => move (route pos (j :: js)).step i

/-- The low byte is the next node of a tree. An extra leading 1
marks its end. The most significant limb can be shorter. -/
def stream (chunks : List Nat) : Nat :=
  chunks.foldr (fun a n => a + (n <<< 320)) 0

/-- At the root we split immediately. Later nodes first contract
once. The midpoint belongs to both closed children. -/
theorem sides {pos : Bool} (p : List Nat) (j : Nat) (hj : j < 7)
    (l : Checked (route pos (j :: p)))
    (r : Checked (route pos ((j + 7) :: p))) : Checked (route pos p) := by
  have h : ¬ j + 7 < 7 := by omega
  cases p with
  | nil =>
    simp only [route, move, if_pos hj, if_neg h, Nat.add_sub_cancel] at l r
    exact branch 0 j l r
  | cons i p =>
    rw [route, move, if_pos hj] at l
    rw [route, move, if_neg h, Nat.add_sub_cancel] at r
    exact branch 1 j l r

end
end SPR.N8.Atlas445
