import SPR.N9.Normal.Products
import SPR.N9.Normal.Reverse

/-!
# One actual ten-row pattern, with no preferred orientation
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial

/-- Either reading of 1123445677. No direction of the middle comparison is imposed. -/
structure Row where
  D : Data
  ok : D.Valid
  a₀ : Pin D 1 false
  b₀ : Pin D 1 true
  u₀ : Pin D 2 false
  v₀ : Pin D 3 true
  f₀ : Pin D 4 false
  g₀ : Pin D 4 true
  w₀ : Pin D 5 false
  y₀ : Pin D 6 true
  m₀ : Pin D 7 false
  q₀ : Pin D 7 true

namespace Row
variable (L : Row)

abbrev r := L.D.w 1
abbrev a := L.a₀.t
abbrev ρ := L.D.z false true 0
abbrev η := L.D.z true false 0
abbrev b := L.b₀.t
abbrev c := L.D.w 2
abbrev u := L.u₀.t
abbrev ξ := L.D.z true true 0
abbrev π := L.D.z false true 1
abbrev i := L.D.z false false 1
abbrev A := L.D.z true true 1
abbrev v := L.v₀.t
abbrev d := L.D.w 4
abbrev f := L.f₀.t
abbrev B := L.D.z true false 1
abbrev k := L.D.z false false 2
abbrev g := L.g₀.t
abbrev h := L.D.w 5
abbrev w := L.w₀.t
abbrev γ := L.D.z false true 2
abbrev L₃ := L.D.z true false 2
abbrev N := L.D.z true true 2
abbrev δ := L.D.z false true 3
abbrev y := L.y₀.t
abbrev l := L.D.w 7
abbrev m := L.m₀.t
abbrev n := L.D.z false false 3
abbrev W₄ := L.D.z true true 3
abbrev q := L.q₀.t
abbrev z := L.D.w 8
abbrev s := L.D.w 3
abbrev α := L.D.z false false 0
abbrev j := L.D.w 6
abbrev o := L.D.z true false 3

abbrev X := L.D.P false
abbrev C := L.D.P true
abbrev F := L.D.A false false
abbrev F₁ := L.D.A false true
abbrev H := L.D.A true false
abbrev H₁ := L.D.A true true
abbrev E := L.D.W false
abbrev W := L.D.W true
abbrev P := L.D.Q true false
abbrev Q := L.D.Q false true
abbrev S := L.D.Q false false
abbrev K := L.D.Q true true

/-- The two upper quartic blocks are reversed as quartics as well. -/
def flip : Row :=
  ⟨L.D.flip,L.ok.flip,
    Pin.reverse L.ok (by decide) (by decide) L.q₀,
    Pin.reverse L.ok (by decide) (by decide) L.m₀,
    Pin.reverse L.ok (by decide) (by decide) L.y₀,
    Pin.reverse L.ok (by decide) (by decide) L.w₀,
    Pin.reverse L.ok (by decide) (by decide) L.g₀,
    Pin.reverse L.ok (by decide) (by decide) L.f₀,
    Pin.reverse L.ok (by decide) (by decide) L.v₀,
    Pin.reverse L.ok (by decide) (by decide) L.u₀,
    Pin.reverse L.ok (by decide) (by decide) L.b₀,
    Pin.reverse L.ok (by decide) (by decide) L.a₀⟩

/-- Polynomial of degree at most seventeen. -/
def compare := L.F * L.H₁ * L.P + L.F₁ * L.H * L.Q

theorem degree : L.compare.natDegree ≤ 17 := by
  unfold compare
  apply natDegree_add_le_of_degree_le
  · exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (L.ok.edge _ _) (L.ok.edge _ _)))
      (L.ok.sheet _ _).degree)
  exact natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (L.ok.edge _ _) (L.ok.edge _ _)))
    (L.ok.sheet _ _).degree)
end Row

end
end SPR.N9.Residues
