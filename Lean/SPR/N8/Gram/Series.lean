import SPR.N8.Gram.Safe

/-!
# Horner lists of expressions for the outer summation indices
-/

namespace SPR.N8.Gram

noncomputable section

open SPR.N6.Tail SPR.N6.Tail.TermEncoding
open scoped Pointwise
open Certificate.Radix
open Lean.Grind.CommRing ExprValue SyntaxBounds

namespace Series

abbrev Seq := List Expr

/-- Read the list starting with the constant coefficient. -/
def read (x : ℕ → ℝ) (u : ℝ) : Seq → ℝ
  | [] => 0
  | a :: l => value x a + u * read x u l

def plus : Seq → Seq → Seq
  | [], b => b
  | a, [] => a
  | a :: l, b :: m => .add a b :: plus l m

def negate : Seq → Seq
  | [] => []
  | a :: l => .neg a :: negate l

def scale (e : Expr) : Seq → Seq
  | [] => []
  | a :: l => .mul e a :: scale e l

/-- Ordinary convolution, with the offset encoded by an initial zero. -/
def times : Seq → Seq → Seq
  | [], _ => []
  | [a], r => scale a r
  | a :: b :: l, r => plus (scale a r) (.natCast 0 :: times (b :: l) r)

def power (l : Seq) : ℕ → Seq
  | 0 => [.natCast 1]
  | n + 1 => times (power l n) l

variable (x : ℕ → ℝ) (u : ℝ)

theorem plus_spec (l m : Seq) : read x u (plus l m) = read x u l + read x u m := by
  induction l generalizing m with
  | nil => simp [plus, read]
  | cons a l ih =>
    cases m with
    | nil => simp [plus, read]
    | cons b m =>
      simp only [plus, read, value, ih]
      ring

theorem negate_spec (l : Seq) : read x u (negate l) = -read x u l := by
  induction l with
  | nil => simp [read, negate]
  | cons a l ih =>
    simp only [negate, read, value, ih]
    ring

theorem scale_spec (e : Expr) (l : Seq) : read x u (scale e l) = value x e * read x u l := by
  induction l with
  | nil => simp [read, scale]
  | cons a l ih =>
    simp only [scale, read, value, ih]
    ring

theorem times_spec (l m : Seq) : read x u (times l m) = read x u l * read x u m := by
  induction l with
  | nil => simp [times, read]
  | cons a l ih =>
    cases l with
    | nil => simp [times, read, scale_spec]
    | cons b l =>
      rw [times, plus_spec, scale_spec, read, ih, value]
      simp only [read]
      push_cast
      ring

theorem power_spec (l : Seq) (n : ℕ) : read x u (power l n) = read x u l ^ n := by
  induction n with
  | zero => simp [power, value, read]
  | succ n ih => rw [power, times_spec, ih, pow_succ]

/-- Split off a single variable without expanding the coefficient expressions. -/
def slices (i : ℕ) : Expr → Seq
  | .var j => if i = j then [.natCast 0, .natCast 1] else [.var j]
  | .neg e => negate (slices i e)
  | .add e f => plus (slices i e) (slices i f)
  | .sub e f => plus (slices i e) (negate (slices i f))
  | .mul e f => times (slices i e) (slices i f)
  | .pow e n => power (slices i e) n
  | e => [e]

theorem slices_spec (i : ℕ) (e : Expr) : read x (x i) (slices i e) = value x e := by
  induction e with
  | var j =>
    by_cases h : i = j <;> simp [slices, h, value, read]
  | num _ | intCast _ | natCast _ => simp [slices, read]
  | neg e ih => rw [slices, negate_spec, ih, value]
  | add e f ih jh => rw [slices, plus_spec, ih, jh, value]
  | sub e f ih jh => rw [slices, plus_spec, negate_spec, ih, jh, value, sub_eq_add_neg]
  | mul e f ih jh => rw [slices, times_spec, ih, jh, value]
  | pow e n ih => rw [slices, power_spec, ih, value]

end Series

end
end SPR.N8.Gram
