import SPR.N8.Certificate.Orthant

/-!
# Exact bisection with half-open intervals

A split assigns the midpoint to its right child. The coordinate
x = (l+rX)/(d+dX) therefore needs only finite X ≥ 0, even at a cut.
No density argument and no lower bound on a strict test are needed.
-/

namespace SPR.N8.Certificate

open Lean.Grind.CommRing SPR.N6.Tail.ExprValue

/-- Four ordered coordinates. -/
structure Quad (α : Type) where
  a : α
  u : α
  k : α
  w : α

/-- Assignment by the coordinate number. -/
def Quad.vec {α : Type} [Zero α] (v : Quad α) : ℕ → α
  | 0 => v.a
  | 1 => v.u
  | 2 => v.k
  | 3 => v.w
  | _ => 0

/-- Interval with a common positive denominator. -/
structure Span where
  l : ℕ
  r : ℕ
  d : ℕ

namespace Span

def Has (s : Span) (x : ℝ) : Prop := 0 < s.d ∧ s.l ≤ s.d*x ∧ s.d*x < s.r

def low (s : Span) : Span := ⟨2*s.l,s.l+s.r,2*s.d⟩
def high (s : Span) : Span := ⟨s.l+s.r,2*s.r,2*s.d⟩

theorem split {s : Span} {x : ℝ} (h : s.Has x) : s.low.Has x ∨ s.high.Has x := by
  obtain ⟨hd,hl,hr⟩ := h
  simp only [low,high,Has,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  rcases lt_or_ge (2*s.d*x) (s.l+s.r : ℝ) with hm | hm
  · exact .inl ⟨by omega,by linarith,hm⟩
  · exact .inr ⟨by omega,hm,by linarith⟩

/-- The affine numerator of the interval map. -/
def top (s : Span) (i : ℕ) : Expr :=
  .add (.natCast s.l) (.mul (.natCast s.r) (.var i))

/-- Its strictly positive affine denominator. -/
def bot (s : Span) (i : ℕ) : Expr :=
  .add (.natCast s.d) (.mul (.natCast s.d) (.var i))

/-- A finite nonnegative preimage including the left endpoint. -/
noncomputable def pre (s : Span) (x : ℝ) : ℝ := (s.d*x-s.l)/(s.r-s.d*x)

theorem pre_nonneg {s : Span} {x : ℝ} (h : s.Has x) : 0 ≤ s.pre x :=
  div_nonneg (sub_nonneg.mpr h.2.1) (sub_pos.mpr h.2.2).le

theorem top_eq {s : Span} {x : ℝ} (h : s.Has x) {v : ℕ → ℝ} {i : ℕ}
    (he : v i = s.pre x) : value v (s.top i) = x * value v (s.bot i) := by
  have hp := sub_pos.mpr h.2.2
  simp only [top,bot,value,he,pre]
  field_simp
  ring

theorem bot_pos {s : Span} {x : ℝ} (h : s.Has x) {v : ℕ → ℝ} {i : ℕ}
    (he : v i = s.pre x) : 0 < value v (s.bot i) := by
  have hd := h.1
  have hv := pre_nonneg h
  simp only [bot,value,he]
  positivity

end Span

abbrev Region := Quad Span
abbrev Input := Quad ℝ

/-- Simultaneous membership in each coordinate. -/
def Inside (q : Region) (z : Input) : Prop :=
  q.a.Has z.a ∧ q.u.Has z.u ∧ q.k.Has z.k ∧ q.w.Has z.w

/-- Bisection in the indicated coordinate. -/
def child (q : Region) (i : ℕ) (f : Span → Span) : Region :=
  match i with
  | 0 => {q with a := f q.a}
  | 1 => {q with u := f q.u}
  | 2 => {q with k := f q.k}
  | _ => {q with w := f q.w}

theorem bisect {q : Region} {z : Input} (h : Inside q z) (i : ℕ) :
    Inside (child q i Span.low) z ∨ Inside (child q i Span.high) z := by
  obtain ⟨a,u,k,w⟩ := h
  match i with
  | 0 => exact (Span.split a).imp (fun h ↦ ⟨h,u,k,w⟩) (fun h ↦ ⟨h,u,k,w⟩)
  | 1 => exact (Span.split u).imp (fun h ↦ ⟨a,h,k,w⟩) (fun h ↦ ⟨a,h,k,w⟩)
  | 2 => exact (Span.split k).imp (fun h ↦ ⟨a,u,h,w⟩) (fun h ↦ ⟨a,u,h,w⟩)
  | _+3 => exact (Span.split w).imp (fun h ↦ ⟨a,u,k,h⟩) (fun h ↦ ⟨a,u,k,h⟩)

/-- Orthant point corresponding to the given coordinates. -/
noncomputable def preimage (q : Region) (z : Input) : ℕ → ℝ :=
  Quad.vec ⟨q.a.pre z.a,q.u.pre z.u,q.k.pre z.k,q.w.pre z.w⟩

theorem preimage_nonneg {q : Region} {z : Input} (h : Inside q z) (i : ℕ) :
    0 ≤ preimage q z i := by
  obtain ⟨a,u,k,w⟩ := h
  match i with
  | 0 => exact Span.pre_nonneg a
  | 1 => exact Span.pre_nonneg u
  | 2 => exact Span.pre_nonneg k
  | 3 => exact Span.pre_nonneg w
  | _+4 => exact le_rfl

end SPR.N8.Certificate
