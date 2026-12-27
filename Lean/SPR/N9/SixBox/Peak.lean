import SPR.N9.SixBox.Costs
import SPR.N9.SixBox.Measure

/-!
# Uniform bounds for Y and the peak position
-/
namespace SPR.N9.SixBox
noncomputable section

open SPR.N8.Dyadic
namespace Fits
variable {P : Point} {b : Cell} (h : Fits P b)
include h

theorem atOne : val b.c ≤ 1 := (vle.mpr h.cu).trans_eq vone

theorem base : Lo b.base P.Y := by
  have hc := h.atOne
  have hp := P.ap.trans_le h.c.le
  have hn := (Hi.self b.c).comp hc
  have hd := (h.d.mul (Lo.self b.c)).comp
    ((mul_lt_of_lt_one_left hp P.d1).trans_le hc).le
  have hb := (h.l.mul (Lo.self b.c)).comp
    ((mul_lt_of_lt_one_left hp P.b1).trans_le hc).le
  have h₁ := (hn.mul h.d).div hd
    (sub_pos.mpr ((mul_lt_of_lt_one_left hp P.d1).trans_le hc))
  have h₂ := (hn.mul h.k).div hb
    (sub_pos.mpr ((mul_lt_of_lt_one_left hp P.b1).trans_le hc))
  exact (h₁.add h₂).to (P.y_bound h.c.le hc)

theorem peak : Hi b.s P.s := by
  have hv := (Lo.self b.c).comp h.atOne
  have hk := hv.div (Lo.one.add h.base) (Nat.add_pos_left (by decide : 0 < unit) _)
  exact (Hi.one.to P.sp.le P.s1.le).best
    (((Hi.self b.c).add hk).to P.sp.le (P.s_bound h.c.le))

theorem top (w : P.Tests) : Hi b.top P.x :=
  h.y.best (h.peak.to P.xp.le w.limit.le)

end Fits
end
end SPR.N9.SixBox
