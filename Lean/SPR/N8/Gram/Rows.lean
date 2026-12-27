import SPR.N8.Gram.Series

/-!
# Reassembling coefficient triples with nonnegative weights
-/

namespace SPR.N8.Gram

noncomputable section

open SPR.N6.Tail SPR.N6.Tail.TermEncoding
open scoped Pointwise
open Certificate.Radix
open Lean.Grind.CommRing ExprValue SyntaxBounds

open Series

/-- Three polynomial quantities before subtracting the two on the right. -/
structure Row (R : Type) where
  I : R
  J : R
  K : R

namespace Row

def Good (r : Row ℝ) := Safe (r.I - r.J - r.K) r.J r.K

def eval (x : ℕ → ℝ) (r : Row Expr) : Row ℝ :=
  ⟨value x r.I, value x r.J, value x r.K⟩

def run (n : ℕ) (r : Row Expr) : Bool :=
  test n (.sub (.sub r.I r.J) r.K) r.J r.K

def head (s : Seq) : Expr := s[0]?.getD (.natCast 0)

def top (r : Row Seq) : Row Expr := ⟨head r.I, head r.J, head r.K⟩

def rest (r : Row Seq) : Row Seq := ⟨r.I.tail, r.J.tail, r.K.tail⟩

def expandAt (i : ℕ) (r : Row Expr) : Row Seq :=
  ⟨slices i r.I, slices i r.J, slices i r.K⟩

def atIndex (i l : ℕ) (r : Row Expr) : Row Expr :=
  let t := expandAt i r
  ⟨t.I[l]?.getD (.natCast 0), t.J[l]?.getD (.natCast 0), t.K[l]?.getD (.natCast 0)⟩

def cover (i n : ℕ) (r : Row Expr) : Bool :=
  let t := expandAt i r
  t.I.length ≤ n && t.J.length ≤ n && t.K.length ≤ n

variable {x : ℕ → ℝ}

theorem ofRun {n : ℕ} {r : Row Expr} (h : r.run n = true)
    (hx : ∀ i, 0 ≤ x i) : (r.eval x).Good :=
  ofTest h hx

private theorem split (u : ℝ) (l : Seq) :
    Series.read x u l = value x (head l) + u * Series.read x u l.tail := by
  cases l <;> simp [head, Series.read, value]

private theorem combine (u : ℝ) (hu : 0 ≤ u) (t : Row Seq) (n : ℕ)
    (hi : t.I.length ≤ n) (hj : t.J.length ≤ n) (hk : t.K.length ≤ n)
    (h : ∀ l < n, Good ⟨value x (t.I[l]?.getD (.natCast 0)),
      value x (t.J[l]?.getD (.natCast 0)), value x (t.K[l]?.getD (.natCast 0))⟩) :
    Good ⟨Series.read x u t.I, Series.read x u t.J, Series.read x u t.K⟩ := by
  induction n generalizing t with
  | zero =>
    simp only [Nat.le_zero, List.length_eq_zero_iff] at hi hj hk
    simpa only [Good, hi, hj, hk, Series.read, sub_zero] using Safe.zero
  | succ n ih =>
    have h₁ : (t.top.eval x).Good := by
      simpa [Good, eval, top, head] using h 0 (by omega)
    have h₂ := ih t.rest (by simp [rest]; omega) (by simp [rest]; omega)
      (by simp [rest]; omega) (fun l hl => by simpa [rest] using h (l + 1) (by omega))
    dsimp only [Good, top, eval] at h₁
    dsimp only [Good, rest] at h₂
    dsimp only [Good]
    rw [split u t.I, split u t.J, split u t.K]
    have he := h₁.add (h₂.scale hu)
    convert he using 1
    ring

/-- The range proof rules out dropping any term of higher degree. -/
theorem ofCover {i n : ℕ} {r : Row Expr} (hc : r.cover i n = true)
    (h : ∀ l < n, ((r.atIndex i l).eval x).Good) (hx : 0 ≤ x i) : (r.eval x).Good := by
  simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at hc
  simpa only [expandAt, slices_spec, eval] using
    combine (x i) hx (r.expandAt i) n hc.1.1 hc.1.2 hc.2 h

end Row

end
end SPR.N8.Gram
