import SPR.N8.Bounds566.CostPass
import SPR.N8.Bounds566.Thin
import SPR.N8.Bounds566.FirstPay
import SPR.N8.Dyadic.Cross

/-!
# The reference point for the two price tests
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Cell

variable (b : Cell)

/-- The reference can be chosen using the bound for V, without
knowing the actual position of the fourth contact. -/
def pivot (A : Profile) := min A.I (val b.T)

end Cell

namespace Fits

theorem pivot (h : Fits A b) : A.V ≤ b.pivot A := le_min A.VI.le h.T.le

theorem length (h : Fits A b) : Lo b.length (A.length (b.pivot A)) := by
  have hp := A.tp.trans_le (A.jdiff h.pivot)
  exact h.X.discount (h.i.min (Lo.self b.T)) hp.le le_rfl

theorem height (h : Fits A b) : Lo b.height (A.height (b.pivot A)) := by
  have ht : Hi b.T (b.pivot A) := ⟨A.Vp.le.trans h.pivot, min_le_right _ _⟩
  exact h.alpha.mul (h.scale ht (A.XV.trans_le h.pivot) (min_le_left _ _))

theorem tightenZ (h : Fits A b) : Lo b.tightenZ A.Z := by
  have hp := A.Zp
  have hz := A.earlyZ h.pivot h.height.le h.length.le (nn _) (nn _)
  have hj := (h.length.le.trans_lt (A.jone h.pivot)).le
  have hv : Hi (3 * b.mu) (3 * A.μ) := by simpa using h.mu.times 3
  have hh := (hv.mul (Hi.compl (Lo.self b.length) hj)).cut
    ((Lo.self b.height).mul (Lo.self b.length)) (by positivity : 0 ≤ 4 * A.Z) hz.le
  exact h.z.best hh.fourth

end Fits

end
end SPR.N8.Bounds566
