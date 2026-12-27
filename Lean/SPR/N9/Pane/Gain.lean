import SPR.N9.Pane.Profile

/-!
# Three lower bounds for the displacement gain
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem base : Lo (quot (unit-r.I) r.I) ((1-G.i)/G.i) :=
  (h.I.comp G.i1.le).div h.I G.ip

theorem unitGain : Lo (quot unit r.I) G.amp := by
  apply (Lo.one.div h.I G.ip).to
  have hi := G.ip
  have hz := G.zp
  unfold Geometry.amp
  field_simp
  linarith only [G.ia,mul_pos (sub_pos.mpr G.i1) (sub_pos.mpr G.base)]

theorem shiftGain : Lo (quot (quot (unit-r.I) r.I) r.Z) G.amp := by
  apply (h.base.div h.Z G.zp).to
  unfold Geometry.amp
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ G.zp.le
  exact le_mul_of_one_le_right h.base.nn G.base.le

theorem gain : Lo r.gain G.amp := by
  apply (h.unitGain.best h.shiftGain).best
  have ha := (h.Z.comp (G.zb.trans G.b1).le).sub h.B G.ba.le
  have hu := h.h.div (h.M.mul h.highL) (mul_pos G.mp G.lp')
  exact (h.base.mul (h.R.add (hu.mul (Lo.one.add (ha.mul h.R))))).to h.toTests.gain

theorem top : Lo r.top G.top := by
  have ht := (h.Z.mul (h.t.comp (G.tj.trans G.J1).le)).comp
    (mul_le_one₀ (G.zb.trans G.b1).le (money G).le (sub_le_self _ G.tpos.le))
  have hj := (h.Z.mul (h.j.comp G.J1.le)).comp
    (mul_le_one₀ (G.zb.trans G.b1).le (sub_pos.mpr G.J1).le (sub_le_self _ G.Jpos.le))
  exact ht.mul hj

end Fits
end
end SPR.N9.Pane
