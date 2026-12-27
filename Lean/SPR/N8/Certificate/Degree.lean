import SPR.N8.Certificate.Box

/-!
# Denominators of multihomogeneous terms

Track a separate clearing degree in each coordinate. Sums use the
componentwise maximum. For products and powers no padding is needed.
-/

namespace SPR.N8.Certificate

open Lean.Grind.CommRing SPR.N6.Tail.ExprValue

abbrev Degree := Quad ℕ

namespace Degree

def plus (x y : Degree) : Degree := ⟨x.a+y.a,x.u+y.u,x.k+y.k,x.w+y.w⟩

def times (x : Degree) (n : ℕ) : Degree := ⟨x.a*n,x.u*n,x.k*n,x.w*n⟩

def join (x y : Degree) : Degree := ⟨max x.a y.a,max x.u y.u,max x.k y.k,max x.w y.w⟩

def gap (x y : Degree) : Degree := ⟨y.a-x.a,y.u-x.u,y.k-x.k,y.w-x.w⟩

def zero : Degree := ⟨0,0,0,0⟩

theorem left (x y : Degree) : plus x (gap x y) = join x y := by
  simp [plus,gap,join]
  omega

theorem right (x y : Degree) : plus y (gap y x) = join x y := by
  rw [left]
  simp [join,max_comm]

/-- Multiply only by nontrivial powers to reduce the cost of evaluation. -/
def push (e b : Expr) (n : ℕ) : Expr := if n = 0 then e else .mul e (.pow b n)

theorem push_eq (v : ℕ → ℝ) (e b : Expr) (n : ℕ) :
    value v (push e b n) = value v e * value v b ^ n := by
  by_cases h : n = 0 <;> simp [push,h,value]

/-- Formal multiplication by the denominator specified by d. -/
def pad (q : Region) (d : Degree) (e : Expr) : Expr :=
  let e₁ := push e (q.a.bot 0) d.a
  let e₂ := push e₁ (q.u.bot 1) d.u
  let e₃ := push e₂ (q.k.bot 2) d.k
  push e₃ (q.w.bot 3) d.w

/-- Real denominator of multidegree d. -/
noncomputable def weight (q : Region) (v : ℕ → ℝ) (d : Degree) : ℝ :=
  value v (q.a.bot 0) ^ d.a * value v (q.u.bot 1) ^ d.u *
    value v (q.k.bot 2) ^ d.k * value v (q.w.bot 3) ^ d.w

variable (q : Region) (v : ℕ → ℝ)

theorem weight_pos {q : Region} {z : Input} (h : Inside q z) (d : Degree) :
    0 < weight q (preimage q z) d := by
  obtain ⟨a,u,k,w⟩ := h
  have ha := Span.bot_pos a (v := preimage q z) (i := 0) rfl
  have hu := Span.bot_pos u (v := preimage q z) (i := 1) rfl
  have hk := Span.bot_pos k (v := preimage q z) (i := 2) rfl
  have hw := Span.bot_pos w (v := preimage q z) (i := 3) rfl
  unfold weight
  positivity

theorem pad_eq (d : Degree) (e : Expr) :
    value v (pad q d e) = value v e * weight q v d := by
  simp only [pad,push_eq,weight,mul_assoc]

theorem weight_zero : weight q v zero = 1 := by simp [weight,zero]

theorem weight_plus (x y : Degree) :
    weight q v (plus x y) = weight q v x * weight q v y := by
  simp only [weight,plus,pow_add]
  ac_rfl

theorem weight_times (x : Degree) (n : ℕ) :
    weight q v (times x n) = weight q v x ^ n := by
  simp only [weight,times,pow_mul,mul_pow]

end Degree

end SPR.N8.Certificate
