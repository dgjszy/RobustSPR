import SPR.N8.Certificate.Project
import SPR.N8.Certificate.Positive

/-!
# Mixed compact and unbounded polynomial coordinates

Only h, u and t are homogenized. V and z range over a whole ray.
-/

namespace SPR.N8.Slope

open Polynomial

noncomputable section

open Lean.Grind.CommRing Certificate SPR.N6.Tail.ExprValue Certificate.Degree

namespace Mixed

def inputPiece (q : Region) : ℕ → Piece
  | 0 => ⟨q.a.top 0,⟨1,0,0,0⟩⟩
  | 1 => ⟨q.u.top 1,⟨0,1,0,0⟩⟩
  | 2 => ⟨q.k.top 2,⟨0,0,1,0⟩⟩
  | j+3 => ⟨.var (j+3),zero⟩

/-- Homogenize in each of the bounded variables separately. -/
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

def ext (x y : ℕ → ℝ) : ℕ → ℝ := fun i => if i < 3 then x i else y i

def new (q : Region) (z : Input) := ext (preimage q z)
def old (z : Input) := ext z.vec

variable (y : ℕ → ℝ)

theorem input_spec {q : Region} {z : Input} (h : Inside q z) (i : ℕ) :
    value (new q z y) (inputPiece q i).num =
      old z y i * weight q (new q z y) (inputPiece q i).deg := by
  obtain ⟨a,u,k,w⟩ := h
  match i with
  | 0 => simpa [inputPiece,weight] using! Span.top_eq a (v := new q z y) (i := 0) rfl
  | 1 => simpa [inputPiece,weight] using! Span.top_eq u (v := new q z y) (i := 1) rfl
  | 2 => simpa [inputPiece,weight] using! Span.top_eq k (v := new q z y) (i := 2) rfl
  | j+3 => simp [inputPiece,weight_zero,value,new,old,ext]

theorem project_spec {q : Region} {z : Input} (h : Inside q z) (e : Expr) :
    value (new q z y) (project q e).num =
      value (old z y) e * weight q (new q z y) (project q e).deg := by
  induction e with
  | var i => exact input_spec y h i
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

end Mixed

end
end SPR.N8.Slope
