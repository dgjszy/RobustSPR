import SPR.N8.Bounds566.DistancePass
import SPR.N8.Bounds566.Payment
import SPR.N8.Projection566.Cutoff
import SPR.N8.Dyadic.Interval

/-!
# Intersecting the reciprocal gap caps
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem ratioA (h : Fits A b) : Lo b.ratioA (A.a / (1 - A.a)) :=
  h.lowA.div (h.lowA.comp A.a1.le) (sub_pos.mpr A.a1)

theorem side (h : Fits A b) : Lo b.side A.side := h.s.mul (h.g.sub h.E (A.e1.trans A.g1).le)

theorem margin (h : Fits A b) : Hi b.margin A.margin :=
  (h.G.mul (h.s.comp A.σ1.le)).sub (h.side.mul h.ratioA) (sub_nonneg.mp A.margin_pos.le)

theorem w (h : Fits A b) : Lo b.w A.w := by
  have h₁ := (h.g.sub Hi.one A.g1.le).to A.linear_w
  have h₂ := (h.C.comp A.c1.le).to A.height_w
  have h₃ := (((Lo.one.add h.u).mul h.side).div h.margin A.margin_pos).to A.sharp
  exact (h₁.best h₂).best h₃

theorem bend (h : Fits A b) : Lo b.bend A.bend :=
  h.w.div (h.n.comp A.N1.le) (sub_pos.mpr A.N1)

theorem upperD (h : Fits A b) : Hi b.upperD A.D := by
  let n := min b.N unit
  have he := A.ceiling_D h.g.le h.w.le (nn _) (h.N.trim A.N1.le).le (atMost _)
  have h₁ := Hi.compl (Lo.self n) (atMost _)
  have h₂ := Lo.compl (Hi.self n) (atMost _)
  exact (h₁.add ((Hi.self n).mul (Hi.self b.w))).cross
    (((Lo.self b.g).mul h₂).add (Lo.self b.w)) A.Dp.le A.D_one.le he

theorem closeD (h : Fits A b) : Fits A b.closeD := by
  have hd := h.D.best h.upperD
  exact { h with D := hd, X := h.X.best (hd.to A.Xp.le A.XD.le) }

end Fits

end
end SPR.N8.Bounds566
