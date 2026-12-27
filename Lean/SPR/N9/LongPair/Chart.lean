import SPR.N9.Shift.Phase
import SPR.N9.Bands.ContactSigns
import SPR.N9.Bands.EdgeSigns
import SPR.N9.Bands.Degree
import SPR.N9.Shift.Products
import SPR.N9.Terminal.Rate
import SPR.N9.Terminal.Gateway

/-!
# Physical nonic layout with two upper contacts
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

open SPR.General SPR.General.Loss

inductive Opening {J : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization J b d)
  | early (a : Mark R 0 true) (b' : Mark R 1 false)
  | moved (a : Mark R 0 true) (b' : Mark R 2 false)
  | late (a : Mark R 1 true) (b' : Mark R 2 false)

/-- All ten marks have the same box, numerator and actual contact system. -/
structure Chart where
  box : Box 9
  num : ℝ[X]
  pat : Pattern
  R : Realization box num pat
  hz : pat.chart.zero = false
  ht : pat.chart.top = false
  opening : Opening R
  three : Mark R 2 true
  four : Mark R 3 false
  fourH : Mark R 3 true
  five : Mark R 4 false
  six : Mark R 5 true
  seven : Mark R 6 false
  sevenH : Mark R 6 true
  eight : Mark R 8 false

namespace Chart
variable (C : Chart)

abbrev u := C.three.x
abbrev v := C.four.x
abbrev f := C.fourH.x
abbrev g := C.five.x
abbrev w := C.six.x
abbrev p := C.seven.x
abbrev q := C.sevenH.x
abbrev e := C.eight.x

abbrev r := C.R.w 1
abbrev c := C.R.w 2
abbrev s := C.R.w 3
abbrev d := C.R.w 4
abbrev h := C.R.w 5
abbrev j := C.R.w 6
abbrev l := C.R.w 7
abbrev z := C.R.w 8

abbrev α := root C.R.ref.stable false false 0
abbrev i := root C.R.ref.stable false false 1
abbrev Y := root C.R.ref.stable false false 2
abbrev O := root C.R.ref.stable false false 3
abbrev ρ := root C.R.ref.stable false true 0
abbrev π := root C.R.ref.stable false true 1
abbrev γ := root C.R.ref.stable false true 2
abbrev δ := root C.R.ref.stable false true 3
abbrev η := root C.R.ref.stable true false 0
abbrev B := root C.R.ref.stable true false 1
abbrev L := root C.R.ref.stable true false 2
abbrev ξ := root C.R.ref.stable true true 0
abbrev K := root C.R.ref.stable true true 1
abbrev N := root C.R.ref.stable true true 2
abbrev W := root C.R.ref.stable true true 3
abbrev o := root C.R.ref.stable true false 3

def start := match C.opening with
  | .moved _ b => b.x
  | _ => C.ρ
def Xw := block C.num false
def Vw := block C.num true
def F := edge C.box false
def H := edge C.box true
def sheet (u v : Bool) := face C.box C.num false u v
def hi := C.num.coeff 8
def lo := C.num.coeff 9
def lead (e u : Bool) := (edge C.box e u).leadingCoeff

theorem degree : C.num.natDegree = 9 := C.R.degree9 C.ht
theorem lead_pos (e u : Bool) : 0 < C.lead e u := edge_lead C.R.ref.stable _ _

end Chart
end
end SPR.N9.LongPair
