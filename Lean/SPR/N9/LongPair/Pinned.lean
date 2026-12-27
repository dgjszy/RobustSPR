import SPR.N9.LongPair.Joint

/-!
# Vanishing of the joint upper jet at both ends
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth

open Set Topology

theorem pq : C.p < C.q := C.pN.trans (C.Nδ.trans C.δq)
theorem zp : 0 < C.p := C.seven.pos
def span : Span := ⟨C.p,C.q,C.pq⟩
abbrev S (t : ℝ) := C.span.shift t

theorem pin (b : Bool) : (C.sheet true true).eval (C.span.node b) = 0 := by
  cases b
  · exact C.seven.zero _ _ (by decide) (by decide)
  · exact C.sevenH.zero _ _ (by decide) (by decide)

theorem flat : jet C.span (C.sheet true true) = 0 := by
  apply read_zero C.pin
  intro b
  have hp := C.zp.trans_le (C.span.lower b)
  have hm : IsLocalMin (fun t => (C.sheet true true).eval t) (C.span.node b) := by
    filter_upwards [Ioi_mem_nhds hp] with t ht
    rw [C.pin b]
    exact (full_sheet C.R.ref true true).nonneg _ (le_of_lt ht)
  exact hm.hasDerivAt_eq_zero ((C.sheet true true).hasDerivAt _)

theorem corner (u v : Bool) :
    C.sheet u v = C.Xw * C.F u + C.Vw * C.H v := rfl


end Chart

end
end SPR.N9.LongPair
