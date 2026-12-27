import SPR.N9.SixBox.Backward
import SPR.N9.SixBox.Cross

/-!
# Bound the numerator using the lower gap, the denominator using c
-/
namespace SPR.N9.SixBox
noncomputable section

open SPR.N8.Dyadic
namespace Fits
variable {P : Point} {b : Cell} (h : Fits P b)
include h

variable (w : P.Tests)
include w

theorem correction : Lo b.correction P.refund := by
  have ha := h.a.sub (h.η w) P.eb.le
  have hh : Lo half P.H := vhalf.le.trans P.half.le
  have h₁ := (hh.mul (Lo.one.add (h.e w))).mul ((h.c.mul (h.B w)).comp P.bb'.le)
  have h₂ := ((h₁.mul ((h.c.mul h.T).comp P.bt'.le)).mul ha).mul ha
  have he := (h.c.to (sub_pos.mpr P.eb).le (sub_le_self _ P.ep.le)).times 2
  norm_num only [Nat.cast_ofNat] at he
  have hu := ((h.D.mul (h.reverse w)).mul h.c).mul (he.add h.z)
  exact (h₂.div hu P.budget_pos).to (P.cross w)

theorem intensity : Lo b.intensity P.Y :=
  h.base.best ((h.d.mul (h.correction w)).to P.y_refund)

end Fits
end
end SPR.N9.SixBox
