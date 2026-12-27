import SPR.N9.LowJet.Polynomial

/-!
# Four sets of nonnegative weights on closed parameter boxes
-/
namespace SPR.N9.LowJet
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


structure Weights where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ

structure Row where
  n : ℕ
  yl : ℕ
  yd : ℕ
  ys : ℕ
  rl : ℕ
  rd : ℕ
  rs : ℕ
  e : Weights
  d : Weights

def row₀ : Row := ⟨12,0,1,1,0,4,5,⟨35,8,51,9,36,14,36,7⟩,⟨0,0,0,0,0,0,0,0⟩⟩
def row₁ : Row := ⟨9,0,1,2,32,3,40,⟨6,2,6,2,2,2,6,2⟩,⟨0,2,1,1,3,0,0,1⟩⟩
def row₂ : Row := ⟨7,1,1,2,32,3,40,⟨4,2,4,2,4,2,4,2⟩,⟨0,0,0,0,0,0,0,0⟩⟩
def row₃ : Row := ⟨2,0,1,1,7,1,8,⟨0,0,0,0,0,0,0,0⟩,⟨1,1,1,1,0,0,0,0⟩⟩

section
variable {R : Type} [Add R] [Sub R] [Mul R] [NatCast R]
def mix (x a b : R) := (N 1 - x) * a + x * b

def Weights.read (s : Weights) (y w r : R) :=
  mix y (mix w (mix r (N s.a) (N s.b)) (mix r (N s.c) (N s.d)))
    (mix w (mix r (N s.e) (N s.f)) (mix r (N s.g) (N s.h)))
end

namespace Row
variable (s : Row)
def bare := form s.n (.var 0 : Expr) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
def axis := subAt 0 (.var 0) (N 2) s.bare
def ratio := subAt 1 (N s.yl + N s.yd * .var 1) (N s.ys) s.axis
def root := subAt 3 (N s.rl + N s.rd * .var 3) (N s.rs) s.ratio
def first := subAt 4 (s.e.read (.var 1) (.var 2) (.var 3)) (N 1) s.root
def second := subAt 5 (s.d.read (.var 1) (.var 2) (.var 3)) (N 1) s.first
def test := Radix.check 4 (turn 3 (turn 2 (turn 1 (turn 0 s.second))))
end Row
end
end SPR.N9.LowJet
