import SPR.N8.Bounds566.CostPass
import SPR.N8.Bounds566.Combined
import SPR.N8.Bounds566.Sample
import SPR.N8.Bounds566.Spread

/-!
# A full pass of the interval estimates
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

theorem Fits.prep (h : Fits A b) : Fits A b.prep :=
  h.first.early.slope.order.fees.tests.even.spread.back.closeD.tighten.boost.back

/-- One contraction preserves *all* actual configurations. -/
theorem Fits.step (h : Fits A b) : Fits A b.step :=
  h.prep.updateH.cancel.firstPay.rebate.joint

end
end SPR.N8.Bounds566
