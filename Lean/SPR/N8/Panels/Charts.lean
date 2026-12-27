import SPR.N8.Panels.Formulas

/-!
# Seven charts for the two distance variables
-/

namespace SPR.N8.Panels

noncomputable section

open Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue

/-- Replace the second and third coordinates by zero. Applied after clearing
all denominators, this projects onto the face d = t = 0. -/
def face : Expr → Expr
  | .var i => if i = 1 ∨ i = 2 then .natCast 0 else .var i
  | .add e f => .add (face e) (face f)
  | .sub e f => .sub (face e) (face f)
  | .mul e f => .mul (face e) (face f)
  | .neg e => .neg (face e)
  | .pow e n => .pow (face e) n
  | e => e

/-- A and B split at D = z. C and D split at z = 1.
E, F and G start at the threshold D = 1/(2+z). -/
inductive Panel
  | A | B | C | D | E | F | G
  deriving DecidableEq

namespace Panel

def kind : Panel → Kind
  | A | B => .thin
  | C => .base
  | D => .improved
  | E | F => .direct
  | G => .far

/-- In B use (z+d)/(1+(2+z)d) to move from z to 1/(2+z). -/
def depth (p : Panel) : Change :=
  let z : Expr := .var 0
  let d : Expr := .var 1
  match p with
  | A => ⟨1, z * d, 1 + d⟩
  | B => ⟨1, z + d, 1 + (2 + z) * d⟩
  | C | D => ⟨1, d, (2 + z) * (1 + d)⟩
  | E | F | G => ⟨1, 1 + (2 + z) * d, 2 + z⟩

/-- The last two charts meet at z = 9/4. -/
def coord (p : Panel) : Change :=
  let r : Expr := .var 0
  match p with
  | A | B => ⟨0, r, 3 + 3 * r⟩
  | C => ⟨0, 1 + 3 * r, 3 + 3 * r⟩
  | D => ⟨0, 1 + r, 1⟩
  | E => ⟨0, r, 1 + r⟩
  | F => ⟨0, 4 + 9 * r, 4 + 4 * r⟩
  | G => ⟨0, 9 + 4 * r, 4⟩

def scaled (p : Panel) := p.coord.apply (p.depth.apply (raw p.kind))

/-- On E only the second term on the face has mixed coefficients.
Its nonnegativity on the face will be proved separately. -/
def table (p : Panel) : Row Expr :=
  if p = E then { p.scaled with J := p.scaled.J - face p.scaled.J } else p.scaled

def group (p : Panel) (a b : ℕ) := (p.table.atIndex 4 a).atIndex 3 b

def ranges (p : Panel) : Bool :=
  p.table.cover 4 5 && (List.range 5).all fun a => (p.table.atIndex 4 a).cover 3 10

def line (p : Panel) (a : ℕ) := ∀ b < 10, (p.group a b).run 3 = true

/-- The two outer summation indices are w and τ. The remaining three
variables are packed together with independent exponent bounds. -/
structure Verified (p : Panel) : Prop where
  exactRanges : p.ranges = true
  lines : ∀ a < 5, p.line a

theorem Verified.good {p : Panel} (h : p.Verified) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (p.table.eval x).Good := by
  have hc := h.exactRanges
  simp only [ranges, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  apply Row.ofCover hc.1 _ (hx 4)
  intro a ha
  apply Row.ofCover (hc.2 a ha) _ (hx 3)
  intro b hb
  exact Row.ofRun (h.lines a ha b hb) hx

end Panel

end
end SPR.N8.Panels
