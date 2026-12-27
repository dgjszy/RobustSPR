import SPR.N9.Origin.Translate
import SPR.N8.Five.Residual
import SPR.N8.Bridge112.Width

/-!
# Two pairs of physical single-end words after cancellation
-/
namespace SPR.N9.Pole44
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8

/-- Original Pin records in the orientation with a zero at the origin. -/
structure Chart where
  D : Data
  ok : D.Valid
  one : Pin D 1 true
  two : Pin D 2 false
  twoH : Pin D 2 true
  three : Pin D 3 false
  four : Pin D 4 true
  five : Pin D 5 false
  fiveH : Pin D 5 true
  /-- The penultimate pin can precede the third upper root, or follow it. -/
  row : ℕ
  rowMin : 6 ≤ row
  rowMax : row ≤ 7
  penult : Pin D row false
  sevenH : Pin D 7 true

namespace Chart

variable (C : Chart)

/-- The first root of the true upper even axis before switching the axes. -/
abbrev zero := C.D.z false true 0

abbrev τ := C.one.t - C.zero
abbrev a := C.two.t - C.zero
abbrev b := C.twoH.t - C.zero
abbrev w := C.three.t - C.zero
abbrev v := C.four.t - C.zero
abbrev x := C.five.t - C.zero
abbrev y := C.fiveH.t - C.zero
abbrev m := C.penult.t - C.zero
abbrev p := C.sevenH.t - C.zero
abbrev r := C.D.w 2 - C.zero
abbrev c := C.D.w 3 - C.zero
abbrev s := C.D.w 4 - C.zero
abbrev d := C.D.w 5 - C.zero
abbrev h := C.D.w 6 - C.zero
abbrev j := C.D.w 7 - C.zero
abbrev l := C.D.w 8 - C.zero
abbrev α := C.D.z true false 0 - C.zero
abbrev i := C.D.z true false 1 - C.zero
abbrev k := C.D.z true false 2 - C.zero
abbrev n := C.D.z true false 3 - C.zero
abbrev ρ := C.D.z true true 0 - C.zero
abbrev π := C.D.z true true 1 - C.zero
abbrev γ := C.D.z true true 2 - C.zero
abbrev δ := C.D.z true true 3 - C.zero
abbrev ε := C.D.z false false 0 - C.zero
abbrev ξ := C.D.z false false 1 - C.zero
abbrev u := C.D.z false false 2 - C.zero
abbrev N := C.D.z false false 3 - C.zero
abbrev η := C.D.z false true 1 - C.zero
abbrev β := C.D.z false true 2 - C.zero
abbrev ν := C.D.z false true 3 - C.zero

theorem pos : 0 < C.zero := C.ok.zpos _ _ _

theorem ordered : C.ε < 0 := sub_neg.mpr (C.ok.order false 0)

theorem αp : 0 < C.α := sub_pos.mpr (C.ok.bands _ _ _ _ _ _ (by decide :
    level false 0 < level true 0))

end Chart
end
end SPR.N9.Pole44
