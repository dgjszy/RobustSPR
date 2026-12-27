import SPR.N9.Terminal.Levels
import SPR.N9.Terminal.Contact
import SPR.N9.Origin.Translate

/-!
# Two distinct pins in band two before the third contact
-/
namespace SPR.N9.Delayed
noncomputable section

open Polynomial Bands Ratio Shift
open SPR.N9.Terminal

structure Chart where
  D : Data
  ok : D.Valid
  one : Pin D 1 true
  two : Pin D 2 false
  twoH : Pin D 2 true
  three : Pin D 3 false
  fourH : Pin D 4 true
  five : Pin D 5 false
  six : Pin D 6 true
  seven : Pin D 7 false
  sevenH : Pin D 7 true

namespace Chart
variable (C : Chart)

/-- Origin at the first lower even root. Both widths keep every coefficient. -/
abbrev zero := C.D.z false false 0
theorem pos : 0 < C.zero := C.ok.zpos _ _ _
abbrev z := C.one.t - C.zero
abbrev a := C.two.t - C.zero
abbrev b := C.twoH.t - C.zero
abbrev w := C.three.t - C.zero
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

def L := taylor C.zero (compare C.D)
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
theorem bound : C.L.natDegree ≤ 16 :=
  (natDegree_taylor _ _).trans_le (degree C.ok)
end Chart

namespace Chart
variable (C : Chart)

theorem origin : 0 < C.ω := sub_pos.mpr (C.ok.order false 0)
theorem ωα : C.ω < C.α :=
  sub_lt_sub_right (C.ok.bands false true true false 0 0 (by decide)) _
theorem αz : C.α < C.z :=
  sub_lt_sub_right (C.one.after true false 0 (by decide) (by decide)) _
theorem zr : C.z < C.r :=
  sub_lt_sub_right (C.one.right 2 (by decide) (by decide)) _
theorem ra : C.r < C.a :=
  sub_lt_sub_right (C.two.left 2 (by decide) (by decide)) _
theorem aρ : C.a < C.ρ :=
  sub_lt_sub_right (C.two.before true true 0 (by decide) (by decide)) _
theorem ρη : C.ρ < C.η :=
  sub_lt_sub_right (C.ok.bands true true false true 0 1 (by decide)) _
theorem ηξ : C.η < C.ξ :=
  sub_lt_sub_right (C.ok.order false 1) _
theorem ξπ : C.ξ < C.π :=
  sub_lt_sub_right (C.ok.bands false false true true 1 1 (by decide)) _
theorem ηb : C.η < C.b :=
  sub_lt_sub_right (C.twoH.after false true 1 (by decide) (by decide)) _
theorem bc : C.b < C.c :=
  sub_lt_sub_right (C.twoH.right 3 (by decide) (by decide)) _
theorem cw : C.c < C.w :=
  sub_lt_sub_right (C.three.left 3 (by decide) (by decide)) _
theorem wξ : C.w < C.ξ :=
  sub_lt_sub_right (C.three.before false false 1 (by decide) (by decide)) _
theorem πi : C.π < C.i :=
  sub_lt_sub_right (C.ok.order true 1) _
theorem ξs : C.ξ < C.s :=
  sub_lt_sub_right (C.ok.after false false 1 4 (by decide) (by decide)
    (by decide) (by decide)) _
theorem sK : C.s < C.K :=
  sub_lt_sub_right (C.ok.before false false 2 4 (by decide) (by decide)
    (by decide) (by decide)) _
theorem iK : C.i < C.K :=
  sub_lt_sub_right (C.ok.bands true false false false 1 2 (by decide)) _
theorem Kv : C.K < C.v :=
  sub_lt_sub_right (C.fourH.after false false 2 (by decide) (by decide)) _
theorem vd : C.v < C.d :=
  sub_lt_sub_right (C.fourH.right 5 (by decide) (by decide)) _
theorem dx : C.d < C.x :=
  sub_lt_sub_right (C.five.left 5 (by decide) (by decide)) _
theorem xk : C.x < C.k :=
  sub_lt_sub_right (C.five.before false true 2 (by decide) (by decide)) _
theorem kY : C.k < C.Y :=
  sub_lt_sub_right (C.ok.bands false true true false 2 2 (by decide)) _
theorem Yγ : C.Y < C.γ :=
  sub_lt_sub_right (C.ok.order true 2) _
theorem γn : C.γ < C.n :=
  sub_lt_sub_right (C.ok.bands true true false true 2 3 (by decide)) _
theorem ny : C.n < C.y :=
  sub_lt_sub_right (C.six.after false true 3 (by decide) (by decide)) _
theorem yj : C.y < C.j :=
  sub_lt_sub_right (C.six.right 7 (by decide) (by decide)) _
theorem jp : C.j < C.p :=
  sub_lt_sub_right (C.seven.left 7 (by decide) (by decide)) _
theorem pN : C.p < C.N :=
  sub_lt_sub_right (C.seven.before false false 3 (by decide) (by decide)) _
theorem Nδ : C.N < C.δ :=
  sub_lt_sub_right (C.ok.bands false false true true 3 3 (by decide)) _
theorem δq : C.δ < C.q :=
  sub_lt_sub_right (C.sevenH.after true true 3 (by decide) (by decide)) _
theorem ql : C.q < C.l :=
  sub_lt_sub_right (C.sevenH.right 8 (by decide) (by decide)) _
theorem ρc : C.ρ < C.c :=
  sub_lt_sub_right (C.ok.after true true 0 3 (by decide) (by decide)
    (by decide) (by decide)) _
theorem cπ : C.c < C.π :=
  sub_lt_sub_right (C.ok.before true true 1 3 (by decide) (by decide)
    (by decide) (by decide)) _
theorem kh : C.k < C.h :=
  sub_lt_sub_right (C.ok.after false true 2 6 (by decide) (by decide)
    (by decide) (by decide)) _
theorem hn : C.h < C.n :=
  sub_lt_sub_right (C.ok.before false true 3 6 (by decide) (by decide)
    (by decide) (by decide)) _
theorem δO : C.δ < C.O :=
  sub_lt_sub_right (C.ok.order true 3) _

end Chart

end
end SPR.N9.Delayed
