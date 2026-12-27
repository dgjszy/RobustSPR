import SPR.N9.Normal.Reverse

/-!
# Four pairs of internal contacts in a regular nonic certificate
-/

namespace SPR.N9.Cross

noncomputable section

open Polynomial Normal Bands Ratio

/-- The eight active contacts in regions 2,3,5,6, with no endpoint restrictions. -/
structure Frame where
  D : Data
  ok : D.Valid
  low : Pin D 2 false
  high : Pin D 2 true
  early : Pin D 3 false
  early₂ : Pin D 3 true
  mid : Pin D 5 false
  mid₂ : Pin D 5 true
  late : Pin D 6 false
  late₂ : Pin D 6 true

namespace Frame

variable (L : Frame)

abbrev a := L.low.t
abbrev b := L.high.t
abbrev u := L.early.t
abbrev v := L.early₂.t
abbrev x := L.mid.t
abbrev y := L.mid₂.t
abbrev m := L.late.t
abbrev p := L.late₂.t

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
abbrev B := L.D.z true false 1
abbrev ξ := L.D.z true true 0
abbrev β := L.D.z true true 1
abbrev N := L.D.z true true 2
abbrev O := L.D.z true true 3

abbrev Q := L.D.Q false true
abbrev K := L.D.Q true true
abbrev E := L.D.W false
abbrev F := L.D.A false false
abbrev F₁ := L.D.A false true
abbrev P := L.D.P false

/-- Exchange the real and imaginary axes and reflect both in degree four. -/
def flip : Frame :=
  ⟨L.D.flip,L.ok.flip,
    Pin.reverse L.ok (by decide) (by decide) L.late₂,
    Pin.reverse L.ok (by decide) (by decide) L.late,
    Pin.reverse L.ok (by decide) (by decide) L.mid₂,
    Pin.reverse L.ok (by decide) (by decide) L.mid,
    Pin.reverse L.ok (by decide) (by decide) L.early₂,
    Pin.reverse L.ok (by decide) (by decide) L.early,
    Pin.reverse L.ok (by decide) (by decide) L.high,
    Pin.reverse L.ok (by decide) (by decide) L.low⟩

end Frame
end
end SPR.N9.Cross

