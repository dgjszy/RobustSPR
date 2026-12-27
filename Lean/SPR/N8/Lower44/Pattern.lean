import SPR.N8.Five.Data
import SPR.N8.Head.Factor
import SPR.N8.Head.Widths
import SPR.N8.Early.Catalogue

/-!
# The eight selected positions 012344 followed by 56 or 66

The extra position u of Five.Layout is the midpoint of (s,v) here.
Only the first, sixth and seventh nodes are used to factor the lower corner.
-/

namespace SPR.N8.Lower44

open Polynomial

noncomputable section

open Five General General.RadiusBound Middle View

/-- The Boolean b distinguishes the endings 56 and 66.
The third row is not needed for the common projection. -/
def Pattern (k : PhaseChart) (i j : ℕ) (o b : Bool) (t a u v x y m p : Fin k.rows) :=
  k.offset = 0 ∧ k.dropTop = 0 ∧ u < v ∧ x < y ∧ m < p ∧
  cell k i j o t = 0 ∧ cell k i j o a = 1 ∧
  cell k i j o u = 2 ∧ cell k i j o v = 3 ∧
  cell k i j o x = 4 ∧ cell k i j o y = 4 ∧
  cell k i j o m = (if b then 6 else 5) ∧ cell k i j o p = 6 ∧
  source k i j o t = 1 ∧ source k i j o a = 0 ∧
  source k i j o u = 1 ∧ source k i j o v = 4 ∧
  source k i j o x = 3 ∧ source k i j o y = 5 ∧
  source k i j o m = (if b then 5 else 4) ∧ source k i j o p = 7

instance (k : PhaseChart) (i j : ℕ) (o b : Bool) (t a u v x y m p : Fin k.rows) :
    Decidable (Pattern k i j o b t a u v x y m p) := by
  unfold Pattern
  infer_instance

variable {K : Box 8} {W : Witness K} {o b : Bool}
  {t a u v x y m p : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o b t a u v x y m p)

def place : Layout := by
  let f := W.atNode o
  let g := R.root o
  have xy := h.2.2.2.1
  have mp := h.2.2.2.2.1
  have ct := h.2.2.2.2.2.1
  have ca := h.2.2.2.2.2.2.1
  have h₀ : g 2 < f v := (R.compare o v 2).1.mpr (by
    rw [h.2.2.2.2.2.2.2.2.1]; decide)
  have cv := h.2.2.2.2.2.2.2.2.1
  have cx := h.2.2.2.2.2.2.2.2.2.1
  have cy := h.2.2.2.2.2.2.2.2.2.2.1
  have cm := h.2.2.2.2.2.2.2.2.2.2.2.1
  have cp := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨f t,g 0,f a,g 1,g 2,(g 2 + f v)/2,f v,g 3,f x,f y,g 4,g 5,f p,g 6,f m,
    W.atNode_pos _ _,(R.compare o t 0).2.mpr ?_,(R.compare o a 0).1.mpr ?_,
    (R.compare o a 1).2.mpr ?_,R.root_mono _ (by decide),by linarith only [h₀],
    by linarith only [h₀],(R.compare o v 3).2.mpr ?_,(R.compare o x 3).1.mpr ?_,
    W.atNode_mono _ xy,(R.compare o y 4).2.mpr ?_,R.root_mono _ (by decide),
    (R.compare o p 5).1.mpr ?_,(R.compare o p 6).2.mpr ?_,
    (R.compare o m 4).1.mpr ?_,W.atNode_mono _ mp⟩
  all_goals first | rw [ct] | rw [ca] | rw [cv] | rw [cx] | rw [cy] | rw [cp] | rw [cm]
  all_goals cases b <;> decide

end
end SPR.N8.Lower44

