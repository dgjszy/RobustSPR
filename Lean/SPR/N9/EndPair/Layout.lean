import SPR.N9.Split.Close
import SPR.N9.Normal.Reverse
import SPR.N9.Crossing.Limit
import SPR.N9.TwinSlide.Limit

/-!
# Three limiting words read from its last positive slot
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

def word : Pattern := ⟨.positive,1,4,8⟩

theorem digits : (List.range 10).map word.cell = [0,2,2,3,4,5,5,6,7,8] := by decide

inductive Route where
  | old
  | seven
  | eight
  deriving DecidableEq

def route : Route → Pattern
  | .old => word
  | .seven => Crossing.word
  | .eight => TwinSlide.word

/-- The first slot is allowed to be zero. Only slots one to nine are inverted. -/
structure Chart where
  late : Route
  M : Limit.Model (route late)
  ceiling : late ≠ .old → Crossing.Ceiling M
  credit : late = .eight → TwinSlide.Credit M

namespace Chart
variable (C : Chart)

def A := C.M.D.flip
def x (i : Fin 10) := (C.M.t i)⁻¹
abbrev u := C.x 7
abbrev v := C.x 6
abbrev f := C.x 5
abbrev g := C.x 4
abbrev w := C.x 3
abbrev p := C.x 2
abbrev q := C.x 1

abbrev r := C.A.w 1
abbrev c := C.A.w 2
abbrev s := C.A.w 3
abbrev d := C.A.w 4
abbrev h := C.A.w 5
abbrev j := C.A.w 6
abbrev l := C.A.w 7
abbrev z := C.A.w 8

abbrev α := C.A.z false false 0
abbrev i := C.A.z false false 1
abbrev Y := C.A.z false false 2
abbrev O := C.A.z false false 3
abbrev ρ := C.A.z false true 0
abbrev π := C.A.z false true 1
abbrev γ := C.A.z false true 2
abbrev δ := C.A.z false true 3
abbrev η := C.A.z true false 0
abbrev B := C.A.z true false 1
abbrev L := C.A.z true false 2
abbrev ξ := C.A.z true true 0
abbrev K := C.A.z true true 1
abbrev N := C.A.z true true 2
abbrev W := C.A.z true true 3

def start := if C.late = .eight then C.x 8 else C.ρ

def F := C.A.A false
def H := C.A.A true
def Xw := C.A.P false
def Vw := X * C.A.P true
def sheet := C.A.Q

def base := C.Xw * (C.F false * C.F true) * (C.H false + C.H true) +
  C.Vw * (C.H false * C.H true) * (C.F false + C.F true)

theorem tp (i : Fin 10) (hi : 0 < i) : 0 < C.M.t i :=
  C.M.init.trans_lt (C.M.strict hi)

theorem xp (i : Fin 10) (hi : 0 < i) : 0 < C.x i := inv_pos.mpr (C.tp i hi)

theorem reverse (u v : Bool) {x : ℝ} (hp : 0 < x) :
    (C.sheet u v).eval x⁻¹ = x⁻¹ ^ 9 * (C.M.D.Q v u).eval x := by
  simp only [sheet,A,Data.flip,Data.Q,Bool.not_false,Bool.not_true,eval_add,eval_mul,eval_X,
    reflected (C.M.deg _) hp,reflected (C.M.edge _ _) hp]
  field_simp
  ring

end Chart

end
end SPR.N9.EndPair
