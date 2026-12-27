import SPR.N9.Trim.Close
import SPR.N9.Normal.Products

/-!
# The positive terminal seven on the lower constant face
-/
namespace SPR.N9.LastSeven
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology

def word : Pattern := ⟨.positive,3,6,10⟩

theorem digits : word.word = [0,1,1,3,3,4,5,6,6,7] := by decide

/-- No assumption that the first frequency stays strictly positive. -/
abbrev Face := Model word

namespace Face
variable (M : Face)
abbrev a := M.t 0
abbrev b := M.t 1
abbrev u := M.t 2
abbrev v := M.t 3
abbrev f := M.t 4
abbrev g := M.t 5
abbrev w := M.t 6
abbrev y := M.t 7
abbrev m := M.t 8
abbrev q := M.t 9
abbrev r := M.D.w 1
abbrev c := M.D.w 2
abbrev s := M.D.w 3
abbrev d := M.D.w 4
abbrev h := M.D.w 5
abbrev j := M.D.w 6
abbrev l := M.D.w 7
abbrev z := M.D.w 8
abbrev α := M.D.z false false 0
abbrev i := M.D.z false false 1
abbrev k := M.D.z false false 2
abbrev n := M.D.z false false 3
abbrev ρ := M.D.z false true 0
abbrev π := M.D.z false true 1
abbrev γ := M.D.z false true 2
abbrev δ := M.D.z false true 3
abbrev η := M.D.z true false 0
abbrev B := M.D.z true false 1
abbrev L := M.D.z true false 2
abbrev o := M.D.z true false 3
abbrev ξ := M.D.z true true 0
abbrev A := M.D.z true true 1
abbrev N := M.D.z true true 2
abbrev W := M.D.z true true 3

end Face

end
end SPR.N9.LastSeven
