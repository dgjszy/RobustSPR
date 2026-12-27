import SPR.N9.Terminal.Gateway
import SPR.N9.Origin.Translate

/-!
# Root names in the shifted terminal chart
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

inductive Opening (D : Data)
  | early (z : Pin D 1 true) (a : Pin D 2 false)
  | late (z : Pin D 2 true) (a : Pin D 3 false)

structure Frame where
  D : Data
  ok : D.Valid
  four : Pin D 4 false
  fourH : Pin D 4 true
  five : Pin D 5 false
  six : Pin D 6 true
  seven : Pin D 7 false
  sevenH : Pin D 7 true

namespace Frame
variable (C : Frame)

/-- Origin at the first lower even root. Both widths keep every coefficient. -/
abbrev zero := C.D.z false false 0
theorem pos : 0 < C.zero := C.ok.zpos _ _ _
abbrev u := C.four.t - C.zero
abbrev v := C.fourH.t - C.zero
abbrev x := C.five.t - C.zero
abbrev y := C.six.t - C.zero
abbrev p := C.seven.t - C.zero
abbrev q := C.sevenH.t - C.zero
abbrev r := C.D.w 2 - C.zero
abbrev c := C.D.w 3 - C.zero
abbrev s := C.D.w 4 - C.zero
abbrev d := C.D.w 5 - C.zero
abbrev h := C.D.w 6 - C.zero
abbrev j := C.D.w 7 - C.zero
abbrev l := C.D.w 8 - C.zero
abbrev α := C.D.z true false 0 - C.zero
abbrev i := C.D.z true false 1 - C.zero
abbrev Y := C.D.z true false 2 - C.zero
abbrev O := C.D.z true false 3 - C.zero
abbrev ρ := C.D.z true true 0 - C.zero
abbrev π := C.D.z true true 1 - C.zero
abbrev γ := C.D.z true true 2 - C.zero
abbrev δ := C.D.z true true 3 - C.zero

abbrev ξ := C.D.z false false 1 - C.zero
abbrev K := C.D.z false false 2 - C.zero
abbrev N := C.D.z false false 3 - C.zero
abbrev ω := C.D.z false true 0 - C.zero
abbrev η := C.D.z false true 1 - C.zero
abbrev k := C.D.z false true 2 - C.zero
abbrev n := C.D.z false true 3 - C.zero

def base := taylor C.zero (compare C.D)
def Xw := taylor C.zero (C.D.P true)
def Vw := taylor C.zero (C.D.P false)
def F (u : Bool) := taylor C.zero (C.D.A true u)
def H (u : Bool) := taylor C.zero (C.D.A false u)
def sheet (u v : Bool) := taylor C.zero (C.D.Q u v)
def hi := (C.D.P true).coeff 4
def lo := (C.D.P false).coeff 3
def lead (e u : Bool) := (C.D.A e u).coeff 4
theorem hp : 0 < C.hi := C.ok.lead
theorem lead_pos (e u : Bool) : 0 < C.lead e u := C.ok.top _ _
theorem baseDegree : C.base.natDegree ≤ 16 :=
  (natDegree_taylor _ _).trans_le (degree C.ok)
end Frame

end
end SPR.N9.Terminal
