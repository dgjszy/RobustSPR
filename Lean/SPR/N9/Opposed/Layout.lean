import SPR.N9.Normal.Reverse

/-!
# Two opposite saturated spectra and one intervening pair
-/

namespace SPR.N9.Opposed

noncomputable section


open Polynomial Normal Bands Ratio

/-- The same ten contacts are kept after reciprocal reading. -/
structure Layout where
  D : Data
  ok : D.Valid
  first : Pin D 0 true
  low : Pin D 2 false
  high : Pin D 2 true
  early : Pin D 3 false
  early₂ : Pin D 3 true
  mid : Pin D 4 false
  mid₂ : Pin D 4 true
  late : Pin D 6 false
  late₂ : Pin D 6 true
  last : Pin D 8 false

namespace Layout

variable (L : Layout)

abbrev τ := L.first.t
abbrev a := L.low.t
abbrev b := L.high.t
abbrev u := L.early.t
abbrev v := L.early₂.t
abbrev x := L.mid.t
abbrev y := L.mid₂.t
abbrev m := L.late.t
abbrev p := L.late₂.t
abbrev w := L.last.t

abbrev r := L.D.w 1
abbrev c := L.D.w 2
abbrev s := L.D.w 3
abbrev d := L.D.w 4
abbrev h := L.D.w 5
abbrev j := L.D.w 6
abbrev l := L.D.w 7
abbrev z := L.D.w 8

abbrev f := L.D.z false false 0
abbrev i := L.D.z false false 1
abbrev k := L.D.z false false 2
abbrev n := L.D.z false false 3
abbrev ρ := L.D.z false true 0
abbrev π := L.D.z false true 1
abbrev γ := L.D.z false true 2
abbrev δ := L.D.z false true 3
abbrev η := L.D.z true false 0
abbrev B := L.D.z true false 1
abbrev V := L.D.z true false 2
abbrev o := L.D.z true false 3
abbrev ξ := L.D.z true true 0
abbrev β := L.D.z true true 1
abbrev N := L.D.z true true 2
abbrev O := L.D.z true true 3

abbrev S := L.D.Q false false
abbrev Q := L.D.Q false true
abbrev K := L.D.Q true true
abbrev E := L.D.W false
abbrev D₁ := L.D.W true
abbrev F := L.D.A false false
abbrev F₁ := L.D.A false true
abbrev H := L.D.A true false
abbrev H₁ := L.D.A true true
abbrev P := L.D.P false
abbrev T := L.D.P true

end Layout

end
end SPR.N9.Opposed

