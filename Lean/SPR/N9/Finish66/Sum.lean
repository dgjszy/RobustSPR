import SPR.N9.Finish66.Weights

/-!
# Physical Bernstein multipliers and three weighted sums
-/
namespace SPR.N9.Finish66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

namespace Box

variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]
variable (x : Box R) (w : List ℕ)

def fifth (i : ℕ) : R := (N 1-x.p)*N (w.getD i 0)+x.p*N (w.getD (i+1) 0)
def fourth (i : ℕ) := (N 1-x.z)*x.fifth w i+x.z*x.fifth w (i+2)
def third (i : ℕ) := (N 1-N 2*x.d)*x.fourth w i+N 2*x.d*x.fourth w (i+4)
def second (i : ℕ) := (N 21-N 25*x.l)*x.third w i+N 25*x.l*x.third w (i+8)
def short (i : ℕ) := (N 21-N 25*x.l)*N (w.getD i 0)+N 25*x.l*N (w.getD (i+1) 0)

def multiplier (s : Sign) (j : ℕ) :=
  let u := N 5-N 7*x.h
  let v := N 7*x.h
  let c := weight s j
  match s with
  | .low => u^2*x.second c 0+u*v*x.second c 16+v^2*x.second c 32
  | .high => u*x.second c 0+v*x.second c 16
  | .zero => u*x.short c 0+v*x.short c 2

def total (s : Sign) :=
  let m := x.multiplier s
  let initial := m 0*x.Q x.a₀ x.b₀+m 1*x.Q x.a₁ x.b₁
  let group := m 5*x.discount x.a₀ x.b₀+m 6*x.discount x.a₁ x.b₁
  match s with
  | .low => initial+group+m 2*x.Q x.a₂ x.b₂+m 3*x.Q x.a₃ x.b₃+
      m 7*x.discount x.a₂ x.b₂+m 8*x.discount x.a₃ x.b₃+m 10*x.gate
  | .high => initial+group+m 4*x.Q x.a₄ x.b₄+m 9*x.discount x.a₄ x.b₄
  | .zero => initial+m 12*x.a₄

end Box

end
end SPR.N9.Finish66
