import SPR.N8.Bounds566.DistancePass
import SPR.N8.Bounds566.Share

/-!
# Two corner reductions with the early factor cancelled
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem cx (h : Fits A b) : Lo b.cx (A.c * A.X) := h.c₀.mul h.x

theorem front (h : Fits A b) : Lo b.front A.front :=
  ((h.e.mul h.c₀).mul h.x.square).div (h.G.mul (h.ex.comp (sub_nonneg.mp A.eX.le)))
    (mul_pos A.gp A.eX)

theorem main (h : Fits A b) : Lo b.main A.main := by
  apply (h.front.div (h.cx.comp (sub_nonneg.mp A.cX.le)) A.cX).to
  unfold Profile.front Profile.main
  simp [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

theorem ceiling (h : Fits A b) : Hi b.ceiling A.upper := by
  have hv := (h.cx.comp (sub_nonneg.mp A.cX.le)).times 4
  have hx := (h.gx.times 2).mul (h.n.comp A.N1.le)
  simpa [Cell.ceiling, Profile.upper, mul_assoc] using (hv.add (h.gx.mul h.M)).add hx

theorem multiplier (h : Fits A b) :
    Lo b.multiplier (A.X / (A.distance * (1 - A.X))) := by
  have hp := sub_pos.mpr A.X1
  have ht := (h.x.comp A.X1.le).add h.twice
  have hd := h.x.div ht (add_pos_of_pos_of_nonneg hp h.twice.nn)
  apply (hd.to A.edge_div.le).best
  apply ((h.x.mul h.bend).div (h.x.comp A.X1.le) hp).to
  rw [div_le_div_iff₀ hp (mul_pos A.dp hp), ← mul_assoc, mul_le_mul_iff_left₀ hp,
    mul_assoc]
  exact mul_le_of_le_one_right A.Xp.le ((le_div_iff₀ A.dp).mp A.bend_low)

theorem direct (h : Fits A b) : Lo b.direct A.q := by
  have hh := (Lo.one.div h.ceiling A.upper_pos).to A.share.le
  have ht := h.share.div (h.cx.comp (sub_nonneg.mp A.cX.le)) A.cX
  exact ((h.front.mul h.multiplier).mul (hh.best ht)).to A.direct.le

theorem edge (h : Fits A b) : Lo b.edge (A.q * A.M) := by
  have hh := (h.i.sub h.X A.XI.le).div (h.x.comp A.X1.le) (sub_pos.mpr A.X1)
  exact (((h.main.mul h.share).mul hh).mul (h.g.add h.bend)).to A.edge_high.le

theorem cancel (h : Fits A b) : Fits A b.cancel := by
  have hq := h.edge.div h.M A.Mp
  have hm := h.edge.div h.Q A.qp
  rw [mul_div_cancel_right₀ _ A.Mp.ne'] at hq
  rw [mul_div_cancel_left₀ _ A.qp.ne'] at hm
  exact { h with q := (h.q.best h.direct).best hq, m := h.m.best hm }

end Fits

end
end SPR.N8.Bounds566
