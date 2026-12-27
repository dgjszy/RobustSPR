import SPR.N8.Bounds566.CostPass
import SPR.N8.Bounds566.Gain

/-!
# Reciprocal gap and first-leg price contractions
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem bill (h : Fits A b) : Lo b.bill (A.alpha * A.scale A.D) := h.alpha.mul h.scaleD
theorem credit (h : Fits A b) : Lo b.credit A.μ := (h.bill.mul h.z).to A.actual_pay.le

theorem firstPay (h : Fits A b) : Fits A b.firstPay := by
  have ha := ((h.i.sub h.X A.XI.le).mul h.alpha).mul h.z
  have hd := (h.x.add (ha.div h.mu A.μp)).to A.D_cost
  have hv := A.I_cost h.x.le le_rfl
  have hl := h.x.le.trans_lt A.XI
  have hm := h.x.le.trans_lt A.XD
  have hi := ((h.D.sub (Lo.self b.x) hm.le).mul h.mu).ratio (h.alpha.mul h.z)
    (sub_nonneg.mpr hl.le) ((sub_le_self _ (nn _)).trans A.I1.le)
    (sub_le_iff_le_add'.mpr hv)
  have hh := (Hi.self b.x).add hi
  rw [add_sub_cancel] at hh
  have hp := mul_pos A.αp (A.scale_pos A.XD)
  have hz := (lt_div_iff₀ hp).mpr ((mul_comm _ _).trans_lt A.actual_pay)
  have ht := h.mu.ratio h.bill A.Mp.le A.M1.le (A.MZ.trans hz).le
  exact { h.pay h.credit with
    M := h.M.best ht
    d := h.d.best hd
    I := h.I.best hh }

theorem gapD (h : Fits A b) : Lo b.gapD A.gap := by
  have he := h.d.sub h.N (A.NX.trans A.XD).le
  have ht := ((h.g.mul h.d).comp A.gD.le).mul (h.n.comp A.N1.le)
  exact he.div ht (mul_pos (sub_pos.mpr A.gD) (sub_pos.mpr A.N1))

theorem rebate (h : Fits A b) : Fits A b.rebate := by
  have hg := h.E.discount h.g (sub_nonneg.mpr
    ((div_lt_one A.gp).mpr (A.e1.trans A.g1)).le) le_rfl
  have hh := Lo.one.add (hg.mul (((Lo.one.add h.u).mul h.gapD).add h.ratioA))
  exact { h with S := h.S.best (Hi.one.ratio hh A.σp.le A.σ1.le A.rate_upper) }

end Fits

end
end SPR.N8.Bounds566
