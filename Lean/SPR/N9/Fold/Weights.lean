import SPR.N9.Fold.Form

/-!
# Bernstein weights with one extra unit on the price
-/
namespace SPR.N9.Fold
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet

abbrev Cube := Weights × Weights
abbrev Strip := ℕ × ℕ × ℕ
abbrev Face := Strip × Strip
abbrev Plate := Face × Face × Face

inductive Mult
  | linear (a : Cube)
  | quadratic (a b : Plate)

section
variable {R : Type} [Add R] [Sub R] [Mul R] [NatCast R]

def arc (x a b c : R) := mix x (mix x a b) (mix x b c)
def strip (s : Strip) (x : R) := arc x (N s.1) (N s.2.1) (N s.2.2)
def face (s : Face) (b u : R) := mix b (strip s.1 u) (strip s.2 u)
def plate (s : Plate) (a b u : R) :=
  arc a (face s.1 b u) (face s.2.1 b u) (face s.2.2 b u)

def linear (s : Cube) (v a b u : R) := mix v (s.1.read a b u) (s.2.read a b u)
def Mult.read (s : Mult) (v a b u : R) :=
  match s with
  | .linear x => Fold.linear x v a b u
  | .quadratic x y => mix v (plate x a b u) (plate y a b u)
end

def zero : Cube := (⟨0,0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0,0⟩)

/-- The price entries have the constant one already subtracted. -/
def premium : Bool → Bool → Bool → Cube
  | false,false,false => (⟨1,0,0,0,0,0,1,0⟩,⟨0,0,0,0,3,0,1,1⟩)
  | false,false,true => (⟨6,1,4,0,4,1,4,5⟩,⟨4,0,4,0,3,0,5,1⟩)
  | false,true,_ => (⟨1,0,0,0,1,0,1,0⟩,⟨1,0,0,0,1,0,1,0⟩)
  | true,false,false => (⟨0,0,0,0,0,2,8,2⟩,⟨0,3,0,4,0,14,6,0⟩)
  | true,false,true => (⟨0,0,0,0,0,4,6,2⟩,⟨0,0,0,0,0,8,3,4⟩)
  | true,true,_ => zero

def support : Bool → Bool → Bool → Mult
  | false,false,false => .linear (⟨0,1,5,16,0,1,0,1⟩,⟨0,0,0,16,0,0,0,0⟩)
  | false,false,true => .linear (⟨0,1,0,16,0,1,0,1⟩,⟨0,0,0,16,0,0,0,0⟩)
  | false,true,_ => .linear (⟨0,0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0,0⟩)
  | true,false,false => .quadratic
    (((23,23,23),(18,39,16)),((0,6,13),(35,16,54)),((3,1,2),(4,1,0)))
    (((23,61,100),(35,48,80)),((0,0,40),(0,0,15)),((0,0,0),(0,0,0)))
  | true,false,true => .quadratic
    (((24,20,31),(20,22,16)),((0,1,4),(2,0,14)),((1,2,1),(1,1,0)))
    (((24,20,40),(16,19,17)),((0,0,0),(0,0,19)),((0,0,0),(0,0,0)))
  | true,true,false => .linear (⟨1,0,0,0,0,0,0,0⟩,⟨1,0,1,0,0,0,1,0⟩)
  | true,true,true => .linear (⟨1,0,1,0,0,0,0,0⟩,⟨1,0,1,0,0,0,0,0⟩)
end
end SPR.N9.Fold
