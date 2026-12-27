import SPR.N8.Tables33.Formula

/-!
# The nine changes of variables for the long interval
-/

namespace SPR.N8.Tables33

noncomputable section

open Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels

/-- The panels meet at z=3/5, z=1, z=7/4 and z=3.
The change in E encodes z ≤ 1 ≤ z + s. -/
inductive Panel
  | A | B | C | D | E | F | G | H | I
  deriving DecidableEq

namespace Panel

def kind : Panel → Kind
  | A | C => .first
  | B | D | F => .second
  | E => .boundary
  | G => .common
  | H | I => .far

def depth (p : Panel) : Change :=
  let z : Expr := .var 0
  let d : Expr := .var 1
  let m : Expr := .var 4
  match p with
  | A | B | C | D => ⟨1, 1 - z + d, 1⟩
  | E | I => ⟨1, d, 1⟩
  | F => ⟨1, m + d * (1 + z + m), 1 + z + m⟩
  | G => ⟨1, d, 1 + d⟩
  | H => ⟨1, 1 + d, 1⟩

def span (p : Panel) : Change :=
  let z : Expr := .var 0
  let w : Expr := .var 4
  match p with
  | C | D => ⟨4, (1 - z ^ 2) * w, z * (1 + w)⟩
  | E => ⟨4, 2 * w, 5 + 5 * w⟩
  | _ => ⟨4, w, 1 + w⟩

def coord (p : Panel) : Change :=
  let r : Expr := .var 0
  match p with
  | A | B => ⟨0, 3 * r, 5 + 5 * r⟩
  | C | D => ⟨0, 3 + 5 * r, 5 + 5 * r⟩
  | E => ⟨0, 2 * r, 5 + 5 * r⟩
  | F => ⟨0, 4 + 7 * r, 4 + 4 * r⟩
  | G | H => ⟨0, 7 + 12 * r, 4 + 4 * r⟩
  | I => ⟨0, 3 + r, 1⟩

def table (p : Panel) := p.coord.apply (p.span.apply (p.depth.apply (raw p.kind)))

def height : Panel → ℕ
  | A | C => 4
  | E => 22
  | F => 17
  | G => 6
  | _ => 8

def width : Panel → ℕ
  | H | I => 6
  | _ => 4

/-- Slice the two outer variables separately, leaving z,d,t in the radix. -/
def group (p : Panel) (a b : ℕ) := (p.table.atIndex 3 a).atIndex 4 b

def ranges (p : Panel) : Bool :=
  p.table.cover 3 p.width &&
    (List.range p.width).all fun a => (p.table.atIndex 3 a).cover 4 p.height

def line (p : Panel) (a : ℕ) := ∀ b < p.height, (p.group a b).run 3 = true

/-- No coefficient beyond the checked rectangle is left out. -/
structure Verified (p : Panel) : Prop where
  exactRanges : p.ranges = true
  lines : ∀ a < p.width, p.line a

theorem Verified.good {p : Panel} (h : p.Verified) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (p.table.eval x).Good := by
  have hc := h.exactRanges
  simp only [ranges, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  apply Row.ofCover hc.1 _ (hx 3)
  intro a ha
  apply Row.ofCover (hc.2 a ha) _ (hx 4)
  intro b hb
  exact Row.ofRun (h.lines a ha b hb) hx

end Panel

end
end SPR.N8.Tables33
