import SPR.N9.LongPair.Roots
import SPR.N9.LongPair.Pinned
import SPR.N9.LongPair.Widths
import SPR.N9.LongPair.WeakJets

/-!
# Two evaluations of minus the same joint comparison
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth

abbrev E := jet C.span (C.width false)
abbrev D₀ := jet C.span (C.width true)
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
def frontF := const (C.move.k*C.focus false)*(C.newCore*C.S C.δ)
def backH := const (C.focus true)*(C.oddCore*C.S C.N*C.S C.farPole)

theorem jetJ : jet C.span C.J = C.frontF*C.backH := by
  simp only [J,Coupled.jointFactor,Coupled.part,map_mul,map_sub,jet_C,jet_X]
  unfold frontF backH newCore oddCore weight focus S
  rw [const_mul,const_mul]
  unfold Span.shift
  ring

theorem slide : C.backH*(-C.S C.W) = C.topH*(-C.S C.farPole) := by
  rw [topH,C.jetH]
  unfold backH focus
  ring

theorem phase : C.full = C.frontF*(-C.backH)*((-C.evenW)*C.E + (-C.oddW)*C.D₀) := by
  have hs : jet C.span (C.sheet false false) = (-C.evenW)*C.E + (-C.oddW)*C.D₀ := by
    rw [C.corner,E,D₀,C.even,C.odd,map_add,map_mul,map_mul,map_sub,map_sub]
    have he := C.selected
    unfold evenW oddW topF topH at he
    unfold evenW oddW
    linear_combination he
  rw [full,C.cross,map_add,map_mul,C.flat,mul_zero,zero_add,map_mul,C.jetJ,hs]
  ring
 
theorem tension :
    C.full*(-C.S C.W) = (-C.evenW)*C.frontF*(C.topF*C.D₀-C.topH*C.E)*(-C.S C.farPole) := by
  rw [C.phase]
  linear_combination C.frontF*C.D₀*C.S C.farPole*(-1)*C.selected +
    C.frontF*(C.evenW*C.E+C.oddW*C.D₀)*C.slide

def others := jet C.span C.prior*C.S C.negRoot*(-C.S C.remote)

theorem by_roots :
    C.full = const C.leadL*(C.others * (C.S C.first*C.S C.last)) := by
  rw [full,C.allRoots]
  simp only [map_mul,map_sub,jet_C,jet_X]
  unfold others S Span.shift
  ring

end Chart

end
end SPR.N9.LongPair
