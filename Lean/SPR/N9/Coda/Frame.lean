import SPR.N9.Normal.Chords
import SPR.N8.Scale44.Transport
import SPR.N9.Ratio.Cubic

/-!
# The original 0112, 44 and 667 pins in the direct chart
-/
namespace SPR.N9.Coda
noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Scale44
structure Frame where
  D : Data
  ok : D.Valid
  first : Pin D 0 true
  low : Pin D 1 false
  high : Pin D 1 true
  middle : Pin D 2 false
  left : Pin D 4 false
  right : Pin D 4 true
  near : Pin D 6 false
  far : Pin D 6 true
  last : Pin D 7 false
  degree : (D.W true).natDegree ≤ 3

namespace Frame

variable (L : Frame)

abbrev τ := L.first.t
abbrev a := L.low.t
abbrev b := L.high.t
abbrev w := L.middle.t
abbrev x := L.left.t
abbrev y := L.right.t
abbrev p := L.last.t
abbrev u := L.near.t
abbrev v := L.far.t

abbrev r := L.D.w 1
abbrev c := L.D.w 2
abbrev s := L.D.w 3
abbrev d := L.D.w 4
abbrev h := L.D.w 5
abbrev j := L.D.w 6
abbrev l := L.D.w 7
abbrev z := L.D.w 8
abbrev α := L.D.z false false 0
abbrev i := L.D.z false false 1
abbrev k := L.D.z false false 2
abbrev n := L.D.z false false 3
abbrev ρ := L.D.z false true 0
abbrev π := L.D.z false true 1
abbrev γ := L.D.z false true 2
abbrev δ := L.D.z false true 3
abbrev η := L.D.z true false 0
abbrev B := L.D.z true false 1
abbrev N := L.D.z true false 2
abbrev o := L.D.z true false 3

abbrev Q := L.D.Q false false
abbrev P := L.D.P false
abbrev Y := L.D.P true
abbrev F := L.D.A false false
abbrev F₁ := L.D.A false true
abbrev H := L.D.A true false
abbrev E := L.D.W false
abbrev V := L.D.W true
def scale := L.P.coeff 4 * L.F₁.coeff 4
def gain := L.Y.coeff 4 / L.scale

theorem sp : 0 < L.scale := mul_pos (L.ok.lead _) (L.ok.top _ _)
theorem gp : 0 < L.gain := div_pos (L.ok.lead _) L.sp

end Frame
end
end SPR.N9.Coda
