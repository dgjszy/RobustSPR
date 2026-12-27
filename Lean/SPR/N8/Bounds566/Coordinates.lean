import SPR.N8.Bounds566.EarlyPass
import SPR.N8.Bounds566.Cell
import SPR.N8.Dyadic.Parallel

/-!
# Bounds for a, g and the first switch
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem lowA (h : Fits A b) : Lo b.a A.a := (h.p.mul h.e).to A.a_eq.ge
theorem highA (h : Fits A b) : Hi b.aHi A.a := (h.P.mul h.E).to A.ap.le A.a_eq.le
theorem g (h : Fits A b) : Lo b.g A.g :=
  (Lo.one.add (h.u.mul (Lo.compl h.highA A.a1.le))).to A.g_eq.ge
theorem G (h : Fits A b) : Hi b.G A.g :=
  (Hi.one.add (h.U.mul (Hi.compl h.lowA A.a1.le))).to A.gp.le A.g_eq.le

theorem r (h : Fits A b) : Lo b.r A.r := (h.lowA.mul h.q).to A.r_eq.ge
theorem R (h : Fits A b) : Hi b.R A.r := (h.highA.mul h.Q).to A.rp.le A.r_eq.le
theorem gap (h : Fits A b) : Lo b.gap A.ε := Lo.compl h.E A.e1.le
theorem arc (h : Fits A b) : Lo b.arc A.arc := h.s.mul h.gap
theorem Arc (h : Fits A b) : Hi b.Arc A.arc := h.S.mul (Hi.compl h.e A.e1.le)

theorem weight (h : Fits A b) : Lo b.weight A.G :=
  (Lo.one.add (((Lo.compl h.highA A.a1.le).mul h.q).div
    (Hi.compl h.q A.q1.le) (sub_pos.mpr A.q1))).to A.G_eq.ge

theorem first (h : Fits A b) : Fits A b.first := by
  have hs := ((lt_mul_of_one_lt_right A.up A.G1).trans A.uσ).le
  have hc : 1 - A.c = (1 - A.a) * A.arc / ((1 - A.a) * (1 + A.u) + A.arc) := by
    rw [A.c_eq, Profile.arc, mul_assoc (1 - A.a) A.σ]
  have hp := sub_pos.mpr A.a1
  have hu := sub_le_self 1 A.cp.le
  have hl := (Lo.compl h.highA A.a1.le).partial h.arc h.U hp
  have hh := (Hi.compl h.lowA A.a1.le).partial h.Arc h.u hp (hc.ge.trans hu)
  rw [← hc] at hl hh
  have hd := Lo.compl hh hu
  have he := Hi.compl hl hu
  rw [sub_sub_cancel] at hd he
  exact { h with
    s := h.s.best (h.u.to hs)
    U := h.U.best (h.S.to A.up.le hs)
    c := (h.c.best (h.e.to (A.eb.trans A.bc).le)).best hd
    C := h.C.best he }

end Fits

end
end SPR.N8.Bounds566
