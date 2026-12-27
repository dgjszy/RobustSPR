import SPR.N8.Certificate.Degree

/-!
# Certifying a polynomial on one region

Transform only the syntax. A proof by structural induction relates the
cleared expression to the original expression at every point of the
half-open region. All tests can reuse this single proof.
-/

namespace SPR.N8.Certificate

open Lean.Grind.CommRing SPR.N6.Tail.ExprValue Degree

/-- Cleared numerator paired with the powers of the four denominators. -/
structure Piece where
  num : Expr
  deg : Degree

def inputPiece (q : Region) : ℕ → Piece
  | 0 => ⟨q.a.top 0,⟨1,0,0,0⟩⟩
  | 1 => ⟨q.u.top 1,⟨0,1,0,0⟩⟩
  | 2 => ⟨q.k.top 2,⟨0,0,1,0⟩⟩
  | 3 => ⟨q.w.top 3,⟨0,0,0,1⟩⟩
  | _ => ⟨.natCast 0,zero⟩

/-- Pad the two terms of a signed sum to the same multidegree. -/
def combine (q : Region) (op : Expr → Expr → Expr) (x y : Piece) : Piece :=
  ⟨op (pad q (gap x.deg y.deg) x.num) (pad q (gap y.deg x.deg) y.num),
    join x.deg y.deg⟩

/-- Homogenize in each of the four variables separately. -/
def project (q : Region) : Expr → Piece
  | .var i => inputPiece q i
  | .num i => ⟨.num i,zero⟩
  | .natCast i => ⟨.natCast i,zero⟩
  | .intCast i => ⟨.intCast i,zero⟩
  | .neg e => let x := project q e; ⟨.neg x.num,x.deg⟩
  | .add e f => combine q .add (project q e) (project q f)
  | .sub e f => combine q .sub (project q e) (project q f)
  | .mul e f =>
    let x := project q e
    let y := project q f
    ⟨.mul x.num y.num,plus x.deg y.deg⟩
  | .pow e n => let x := project q e; ⟨.pow x.num n,times x.deg n⟩

theorem input_spec {q : Region} {z : Input} (h : Inside q z) (i : ℕ) :
    value (preimage q z) (inputPiece q i).num =
      z.vec i * weight q (preimage q z) (inputPiece q i).deg := by
  obtain ⟨a,u,k,w⟩ := h
  match i with
  | 0 => simpa [Quad.vec,inputPiece,weight] using Span.top_eq a (v := preimage q z) (i := 0) rfl
  | 1 => simpa [Quad.vec,inputPiece,weight] using Span.top_eq u (v := preimage q z) (i := 1) rfl
  | 2 => simpa [Quad.vec,inputPiece,weight] using Span.top_eq k (v := preimage q z) (i := 2) rfl
  | 3 => simpa [Quad.vec,inputPiece,weight] using Span.top_eq w (v := preimage q z) (i := 3) rfl
  | _+4 => simp [Quad.vec,inputPiece,value]

theorem project_spec {q : Region} {z : Input} (h : Inside q z) (e : Expr) :
    value (preimage q z) (project q e).num =
      value z.vec e * weight q (preimage q z) (project q e).deg := by
  induction e with
  | var i => exact input_spec h i
  | num i | natCast i | intCast i => simp [value,project,weight_zero]
  | neg e ih => simp [project,value,ih]
  | add e f ih jh | sub e f ih jh =>
    simp only [project,combine,value,pad_eq,ih,jh,mul_assoc,← weight_plus,left,
      add_mul,sub_mul]
    simp [join,max_comm]
  | mul e f ih jh =>
    simp only [project,value,ih,jh,weight_plus]
    ac_rfl
  | pow e n ih => simp [project,value,ih,weight_times,mul_pow]

/-- Nonnegative on this entire half-open box. -/
def checked (q : Region) (e : Expr) : Bool := orthant (project q e).num

theorem checked_spec {q : Region} {z : Input} {e : Expr} (h : Inside q z)
    (hc : checked q e = true) : 0 ≤ value z.vec e := by
  have hp := orthant_spec hc _ (preimage_nonneg h)
  rw [project_spec h] at hp
  exact nonneg_of_mul_nonneg_left hp (weight_pos h _)

end SPR.N8.Certificate
