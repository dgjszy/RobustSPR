import SPR.N9.EndPair.Span
import SPR.N9.PairWidth.End

/-!
# The same upper pair has both values and both slopes zero
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open SecPair PairWidth Set Topology

theorem pin (b : Bool) : (C.sheet true true).eval (C.span.node b) = 0 := by
  cases b
  · exact C.pinned 2 (by decide) (by cases C.late <;> decide) (by cases C.late <;> decide)
  · exact C.pinned 1 (by decide) (by cases C.late <;> decide) (by cases C.late <;> decide)

theorem flat : jet C.span (C.sheet true true) = 0 := by
  apply read_zero C.pin
  intro b
  have hp := C.pp.trans_le (C.span.lower b)
  have hm : IsLocalMin (fun t => (C.sheet true true).eval t) (C.span.node b) := by
    filter_upwards [Ioi_mem_nhds hp] with t ht
    rw [C.pin b]
    exact C.nonneg true true ht
  exact hm.hasDerivAt_eq_zero ((C.sheet true true).hasDerivAt _)

end Chart

end
end SPR.N9.EndPair
