import SPR.N9.Terminal.WeakJets
import SPR.N9.Terminal.Widths

/-!
# Two factorizations of the same jet at the last two contacts
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth Frame

abbrev E := jet C.B (C.width true)
abbrev D₀ := jet C.B (C.width false)
abbrev topF := jet C.B (C.F true)
abbrev topH := jet C.B (C.H false)
abbrev evenW := jet C.B C.Xw
abbrev oddW := jet C.B C.Vw
abbrev full := jet C.B C.L

theorem selected : C.oddW*C.topH + C.evenW*C.topF = 0 := by
  have he := C.flat
  rw [C.corner,map_add,map_mul,map_mul] at he
  exact he

theorem phase : C.full = C.topF*C.topH*((-C.evenW)*C.E + C.oddW*C.D₀) := by
  have hs : jet C.B (C.sheet true false) = (-C.evenW)*C.E + C.oddW*C.D₀ := by
    rw [C.corner,E,D₀,C.even,C.odd,map_add,map_mul,map_mul,map_sub,map_sub]
    have he := C.selected
    unfold evenW oddW topF topH at he
    unfold evenW oddW
    linear_combination he
  obtain ⟨P,hP⟩ := C.link
  rw [full,hP,map_add,map_mul,C.flat,mul_zero,add_zero,C.cross,map_add,map_mul,C.flat,mul_zero,zero_add,map_mul,map_mul,hs]
  rw [mul_comm (jet C.B (C.H false))]
 
theorem tension :
    C.full = (-C.evenW)*C.topF*(C.topF*C.D₀+C.topH*C.E) := by
  rw [C.phase]
  linear_combination C.topF*C.D₀*C.selected

theorem by_roots :
    C.full = const C.leadL*((jet C.B C.prior * C.S C.first)*C.S C.last) := by
  rw [full,C.allRoots]
  simp only [map_mul,map_sub,jet_C,jet_X]
  rfl

end Chart

end
end SPR.N9.Terminal
