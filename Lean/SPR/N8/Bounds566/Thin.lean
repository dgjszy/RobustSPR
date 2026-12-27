import SPR.N8.Bounds566.CostPass
import SPR.N8.Bounds566.Gain

/-!
# The alternative gain bound when g is close to one
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem growth (h : Fits A b) : Lo b.growth ((1 - A.r * A.X) / (1 - A.c * A.X)) := by
  have hr := A.ra.trans (A.ae.trans (A.eb.trans A.bc))
  have hc := A.cX
  have hl := ((h.c₀.sub h.R hr.le).mul h.x).div (h.cx.comp (sub_nonneg.mp hc.le)) hc
  apply (Lo.one.add hl).to
  rw [le_div_iff₀ hc, add_mul, div_mul_cancel₀ _ hc.ne']
  exact le_of_eq (by ring)

theorem risk (h : Fits A b) : Hi b.risk
    (A.σ * (1 + A.u) * (1 - A.a) * (1 + A.e * (A.κ + A.N)) * (1 - A.Λ)) :=
  (((h.S.mul (Hi.one.add h.U)).mul (h.lowA.comp A.a1.le)).mul h.late).mul
    (h.lambda.comp A.Λ1.le)

theorem safety (h : Fits A b) :
    Lo b.safety (2 * A.G * (1 - A.κ) * (1 - A.N)) := by
  simpa [Cell.safety, mul_assoc] using (h.weight.times 2).mul h.span

theorem thin (h : Fits A b) : Lo b.thin (A.invf 1 A.V) := by
  have hp := div_pos A.rX A.cX
  have hl : 1 - A.loss ≤ A.invf 1 A.V / ((1 - A.r * A.X) / (1 - A.c * A.X)) :=
    (le_div_iff₀ hp).mpr ((mul_comm _ _).le.trans A.thin.le)
  have he := h.risk.discount h.safety (div_pos A.invp hp).le hl
  have ht := h.growth.mul he
  rw [mul_div_cancel₀ _ hp.ne'] at ht
  exact ht

theorem priceV (h : Fits A b) : Lo b.priceV A.vPrice := by
  have hu := add_pos zero_lt_one (mul_pos A.ep (add_pos A.κp A.Np))
  exact (((h.chi.best h.thin).mul (Lo.one.add h.i)).div h.late hu).to A.linear_fee.le

end Fits

end
end SPR.N8.Bounds566
