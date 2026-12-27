import SPR.N9.EndPair.Pinned
import SPR.N9.EndPair.Edges
import SPR.N9.EndPair.Jets

/-!
# Two readings of the same joint jet
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open SecPair PairWidth

abbrev E₀ := jet C.span (C.A.W false)
abbrev D₀ := jet C.span (C.A.W true)
abbrev topF := jet C.span (C.F true)
abbrev topH := jet C.span (C.H true)
abbrev evenW := jet C.span C.Xw
abbrev oddW := jet C.span C.Vw
abbrev full := -jet C.span C.Lp

theorem selected : C.evenW*C.topF + C.oddW*C.topH = 0 := by
  have he := C.flat
  rw [C.corner,map_add,map_mul,map_mul] at he
  exact he

def newCore := C.S C.start*C.S C.π*C.S C.γ
def frontF := const (C.move.k*C.κ)*(C.newCore*C.S C.δ)
def backH := const (C.θ)*(C.oddCore*C.S C.N*C.S C.farPole)

theorem jetJ : jet C.span C.newJ = C.frontF*C.backH := by
  simp only [newJ,Coupled.jointFactor,Coupled.part,map_mul,map_sub,jet_C,jet_X]
  unfold frontF backH newCore oddCore weight κ θ S
  rw [const_mul,const_mul]
  unfold Span.shift
  ring

theorem slide : C.backH*(-C.S C.W) = C.topH*(-C.S C.farPole) := by
  rw [topH,C.jetH]
  unfold backH
  ring

theorem phase : C.full = C.frontF*(-C.backH)*((-C.evenW)*C.E₀ + (-C.oddW)*C.D₀) := by
  have hs : jet C.span (C.sheet false false) = (-C.evenW)*C.E₀ + (-C.oddW)*C.D₀ := by
    rw [C.corner,E₀,D₀,Data.W,Data.W,map_add,map_mul,map_mul,map_sub,map_sub]
    have he := C.selected
    unfold evenW oddW topF topH F H at he
    unfold evenW oddW F H
    linear_combination he
  rw [full,C.cross,map_add,map_mul,C.flat,mul_zero,zero_add,map_mul,C.jetJ,hs]
  ring
 
theorem tension :
    C.full*(-C.S C.W) = (-C.evenW)*C.frontF*(C.topF*C.D₀-C.topH*C.E₀)*(-C.S C.farPole) := by
  rw [C.phase]
  linear_combination C.frontF*C.D₀*C.S C.farPole*(-1)*C.selected +
    C.frontF*(C.evenW*C.E₀+C.oddW*C.D₀)*C.slide

def remainder := -jet C.span C.rem
def others := jet C.span C.prior * C.remainder * (-C.S C.W)

theorem by_roots : C.full*(-C.S C.W) = C.others * (C.S C.first * C.S C.last) := by
  rw [full,C.allRoots]
  simp only [map_mul,map_sub,jet_C,jet_X]
  unfold others remainder S Span.shift
  ring

end Chart

end
end SPR.N9.EndPair
