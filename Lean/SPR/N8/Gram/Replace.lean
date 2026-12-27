import SPR.N8.Gram.Rows

/-!
# One rational change of variables in a row
-/

namespace SPR.N8.Gram

noncomputable section

open SPR.N6.Tail SPR.N6.Tail.TermEncoding
open scoped Pointwise
open Certificate.Radix
open Lean.Grind.CommRing ExprValue SyntaxBounds

/-- The source coordinate i is replaced by a/b. Both may be polynomials
in the new coordinates. The denominator must be positive on the chart. -/
structure Change where
  i : ℕ
  a : Expr
  b : Expr

namespace Change

variable (c : Change)

def pad (e : Expr) (n : ℕ) : Expr :=
  if n = 0 then e else .mul e (.pow c.b n)

def join (op : Expr → Expr → Expr) (e f : Expr) (m n : ℕ) :=
  op (c.pad e (n - m)) (c.pad f (m - n))

def clear : Expr → Expr
  | .var j => if c.i = j then c.a else .var j
  | .add e f => c.join .add (clear e) (clear f) (syntaxDegree e c.i) (syntaxDegree f c.i)
  | .sub e f => c.join .sub (clear e) (clear f) (syntaxDegree e c.i) (syntaxDegree f c.i)
  | .mul e f => .mul (clear e) (clear f)
  | .pow e n => .pow (clear e) n
  | .neg e => .neg (clear e)
  | e => e

def pointAt (x : ℕ → ℝ) := Function.update x c.i (value x c.a / value x c.b)

def degree (r : Row Expr) := bound r.I r.J r.K c.i

def full (m : ℕ) (e : Expr) := c.pad (c.clear e) (m - syntaxDegree e c.i)

/-- All three entries use exactly the same positive scale. -/
def apply (r : Row Expr) : Row Expr :=
  ⟨c.full (c.degree r) r.I, c.full (c.degree r) r.J, c.full (c.degree r) r.K⟩

variable {x : ℕ → ℝ}

theorem pad_spec (e : Expr) (n : ℕ) :
    value x (c.pad e n) = value x e * value x c.b ^ n := by
  by_cases hn : n = 0 <;> simp [pad, hn, value]

private theorem extend (v u : ℝ) (m n : ℕ) :
    v * u ^ m * u ^ (n - m) = v * u ^ max m n := by
  rw [mul_assoc, ← pow_add, show m + (n - m) = max m n by omega]

variable (hb : 0 < value x c.b)
include hb

theorem clear_spec (e : Expr) :
    value x (c.clear e) = value (c.pointAt x) e * value x c.b ^ syntaxDegree e c.i := by
  induction e with
  | var j =>
    by_cases h : c.i = j
    · subst j
      simp [clear, pointAt, value, syntaxDegree, hb.ne']
    · simp [clear, pointAt, value, syntaxDegree, h, Ne.symm h]
  | num _ | intCast _ | natCast _ => simp [clear, syntaxDegree, value]
  | add e f ih jh | sub e f ih jh =>
    simp only [clear, join, value, pad_spec, ih, jh, extend, syntaxDegree]
    rw [max_comm (syntaxDegree f c.i)]
    ring
  | mul e f ih jh =>
    simp only [clear, value, ih, jh, syntaxDegree, pow_add]
    ring
  | pow e n ih =>
    simp only [clear, value, ih, syntaxDegree, mul_pow, ← pow_mul]
    rw [Nat.mul_comm]
  | neg e ih =>
    simp only [clear, value, ih, syntaxDegree, neg_mul]

theorem full_spec (e : Expr) {d : ℕ} (h : syntaxDegree e c.i ≤ d) :
    value x (c.full d e) = value (c.pointAt x) e * value x c.b ^ d := by
  rw [full, pad_spec, c.clear_spec hb, mul_assoc, ← pow_add, Nat.add_sub_of_le h]

theorem spec (r : Row Expr) (h : ((c.apply r).eval x).Good) :
    (r.eval (c.pointAt x)).Good := by
  have hi : syntaxDegree r.I c.i ≤ c.degree r := le_max_left _ _
  have hj : syntaxDegree r.J c.i ≤ c.degree r := le_max_of_le_right (le_max_left _ _)
  have hk : syntaxDegree r.K c.i ≤ c.degree r := le_max_of_le_right (le_max_right _ _)
  dsimp only [apply, Row.eval, Row.Good] at h
  rw [c.full_spec hb _ hi, c.full_spec hb _ hj, c.full_spec hb _ hk, ← sub_mul, ← sub_mul] at h
  exact h.cancel (pow_pos hb _)

end Change

end
end SPR.N8.Gram
