import SPR.N8.Bounds566.EarlyPass
import SPR.N8.Bounds566.Order
import SPR.N8.Projection566.Triangle
import SPR.N8.Projection566.Span

/-!
# Using the odd spacing and last-root estimates
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem base (h : Fits A b) : Lo b.base A.base := by
  have hi := Lo.one.div h.I A.Ip
  rw [Profile.I, one_div_one_div] at hi
  exact (h.g.to A.base_g).best (hi.to A.base_i)

theorem outer (h : Fits A b) :
    Lo b.outer (√(A.ε * A.X) * (1 - A.X)) :=
  (h.gap.mul h.x).sqrt.mul (Lo.compl h.X A.X1.le)

theorem odd (h : Fits A b) :
    Lo (quot (2 * b.outer) (2 * unit + 3 * b.outer)) A.Z := by
  have ht : Hi (2 * unit + 3 * b.outer) (2 + 3 * val b.outer) := by
    simpa using (Hi.one.times 2).add ((Hi.self b.outer).times 3)
  have hh : Lo (2 * b.outer) (2 * val b.outer) := by
    simpa using (Lo.self b.outer).times 2
  have hp := nn b.outer
  exact (hh.div ht (by positivity)).to (A.odd_z hp h.outer.le)

theorem spread (h : Fits A b) : Fits A b.spread := by
  have he := h.base.sub h.E A.base_e.le
  have ha := h.base.add h.gap
  have hn := ha.add (h.gap.mul he).sqrt
  have hh := Hi.compl (ha.mul h.n) (sub_nonneg.mp A.wide.le)
  have hk := h.base.add (h.gap.mul (Lo.one.add ((he.mul h.n).div hh A.wide)))
  exact { h with
    L := h.L.best (Hi.one.ratio hk A.κp.le A.κ1.le A.narrow_κ)
    N := h.N.best (Hi.one.ratio hn A.Np.le A.N1.le A.narrow_N)
    z := h.z.best h.odd }

end Fits

end
end SPR.N8.Bounds566
