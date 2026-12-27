import SPR.N8.Bounds566.EarlyPass
import SPR.N8.Bounds566.Payment
import SPR.N8.Projection566.Sampling

/-!
# Charging both late roots in the slope estimate
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem toll (h : Fits A b) : Lo b.toll A.L := (h.u.mul h.weight).div h.S A.σp

theorem debit (h : Fits A b) : Lo b.debit A.debit :=
  (h.gap.mul h.n).div (Hi.compl h.n A.N1.le) (sub_pos.mpr A.N1)

theorem budget (h : Fits A b) : Hi b.budget A.budget := by
  have hv : Lo (2 * b.debit) (2 * A.debit) := by simpa using h.debit.times 2
  exact Hi.compl hv (sub_nonneg.mp A.budget_pos.le)

theorem fees (h : Fits A b) : Fits A b.fees := by
  have he : Lo (2 * b.gap) (2 * A.ε) := by simpa using h.gap.times 2
  have hn := he.div (Hi.compl h.toll A.L1.le) (sub_pos.mpr A.L1)
  have hv := (lt_add_of_pos_right _
    (div_pos (mul_pos A.εp A.κp) (sub_pos.mpr A.κ1))).trans A.rate
  have hk := h.gap.div (Hi.compl (h.toll.add h.debit) hv.le) (sub_pos.mpr hv)
  have hu := (lt_div_iff₀ A.Gp).mpr A.earn
  have hs := (div_lt_iff₀ A.budget_pos).mpr A.earn
  exact { h with
    s := h.s.best (((h.u.mul h.weight).div h.budget A.budget_pos).to hs.le)
    U := h.U.best ((h.S.mul h.budget).ratio h.weight A.up.le A.u1.le hu.le)
    N := h.N.best (Hi.one.ratio (Lo.one.add hn) A.Np.le A.N1.le A.n_rate)
    L := h.L.best (Hi.one.ratio (Lo.one.add hk) A.κp.le A.κ1.le A.k_rate) }

end Fits

end
end SPR.N8.Bounds566
