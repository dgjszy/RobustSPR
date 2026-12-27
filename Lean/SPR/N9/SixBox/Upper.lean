import SPR.N9.SixBox.Tangent
import SPR.N9.SixBox.Ratio

/-!
# Pay the late test before updating height and surplus
-/
namespace SPR.N9.SixBox
noncomputable section

open SPR.N8.Dyadic
namespace Fits
variable {P : Point} {b : Cell} (h : Fits P b)
include h

variable (w : P.Tests)
include w

theorem rate : Lo b.rate P.rate :=
  ((position ((h.intensity w).mul h.x)).mul (Lo.one.add (h.e w))).mul
    (Lo.one.add ((h.d.mul (h.e w)).div ((h.d.mul h.x).comp P.xD.le)
      (sub_pos.mpr P.xD)))

theorem upper : Hi b.upper P.D := by
  have hz := ((h.h.comp P.h1.le).mul ((h.B w).comp P.b1.le)).mul (h.rate w)
  have hh := P.rate_upper w
  exact h.D.best ((hz.comp (by linarith only [hh,P.dp])).to P.dp.le hh)

theorem height : Hi b.height P.H :=
  h.h.best (((h.upper w).mul (h.both w)).to P.hp.le (P.allowed w).le)

theorem θ : Hi b.θ (1 - 1 / P.J) := by
  have hp := P.hp.trans (P.allowed w)
  have hk : Lo half (1 / 2) := vhalf.le
  have he := (hk.div ((h.upper w).mul (h.both w)) hp).to (P.share w)
  exact he.comp ((div_lt_one (zero_lt_one.trans w.surplus)).mpr w.surplus).le

end Fits
end
end SPR.N9.SixBox
