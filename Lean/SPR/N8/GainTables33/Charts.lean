import SPR.N8.GainTables33.Formula

/-!
# The four charts after clearing the short - interval prices
-/

namespace SPR.N8.GainTables33

noncomputable section

open Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


inductive Panel
  | A | B | C | D | E
  deriving DecidableEq

namespace Panel

def kind : Panel → Kind
  | A | B => .small
  | C => .mid
  | D => .edge
  | E => .large

def depth (p : Panel) : Change :=
  let z : Expr := .var 0
  let d : Expr := .var 1
  match p with
  | A => ⟨1, z * d, 1 + d⟩
  | B => ⟨1, z * (2 + z) + d, (2 + z) * (1 + d)⟩
  | C => ⟨1, d, (2 + z) * (1 + d)⟩
  | D | E => ⟨1, 1 + (2 + z) * d, 2 + z⟩

def coord (p : Panel) : Change :=
  let r : Expr := .var 0
  match p with
  | A | B => ⟨0, r, 3 + 3 * r⟩
  | C => ⟨0, 1 + 3 * r, 3 + 3 * r⟩
  | D => ⟨0, 1 + 2 * r, 3 + 3 * r⟩
  | E => ⟨0, r, 3 + 3 * r⟩

def table (p : Panel) : Row Expr :=
  let r := p.coord.apply (p.depth.apply (raw p.kind))
  let c : Expr := (1 + (.var 3 : Expr)) ^ 2
  ⟨r.I * c, r.J * c, r.K * c⟩

def height (_ : Panel) := 4
def width (_ : Panel) := 8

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
end SPR.N8.GainTables33
