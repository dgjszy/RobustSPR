import SPR.N9.SixBox.Fits

/-!
# Simultaneous bounds on the coefficients and the remaining distance
-/
namespace SPR.N9.SixBox
noncomputable section

open SPR.N8.Dyadic
namespace Fits
variable {P : Point} {b : Cell} (h : Fits P b)
include h

theorem k : Lo b.k P.k := by
  have hk := h.l.times 2
  norm_num only [Nat.cast_ofNat] at hk
  exact (h.l.to P.bk.le).best (hk.sub h.T (by linarith only [P.bp,P.tb]))

theorem g : Lo b.g P.g := by
  have hh : Lo half P.H := vhalf.le.trans P.half.le
  rw [Point.g,add_sub_assoc]
  exact (Lo.one.add h.l).add (hh.sub h.T P.th.le)

theorem z : Hi b.z P.Z := by
  have hn := Lo.one.div (h.a.comp P.a1.le) (sub_pos.mpr P.a1)
  have hd := h.d.div ((h.d.mul h.a).comp P.bD.le) (sub_pos.mpr P.bD)
  have hb := h.k.div ((h.l.mul h.a).comp P.bB.le) (sub_pos.mpr P.bB)
  exact (Hi.one.to P.zp.le P.z1.le).best (Hi.one.cap ((hn.add hd).add hb) P.z1.le)

end Fits
end
end SPR.N9.SixBox
