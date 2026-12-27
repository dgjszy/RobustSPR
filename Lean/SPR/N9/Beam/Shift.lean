import SPR.N9.Beam.Pivot

/-!
# Monotone transfer to the actual first mark in region three
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


open Ratio

theorem shift_B :
    tilt P.L.c P.L.r P.L.s P.L.v P.L.d P.L.h <
    tilt P.L.c P.L.r P.L.s P.L.v P.L.d P.L.B := by
  apply transfer P.L.rp.le P.L.rc P.L.cs P.L.sv P.L.vd P.L.df P.L.fB
    (P.L.Bk.trans P.L.kg) P.L.gh
  have hh := P.L.down
  rw [gain] at hh
  linarith! only [hh,step_left P.L.fg P.L.αη (P.L.ηv.trans P.L.vf),
    step_left P.L.fg P.L.iv P.L.vf]

theorem shift_id {x : ℝ} (hx : P.L.v < x) :
    tilt P.L.c P.L.r P.L.u P.L.v P.L.d x =
      tilt P.L.c P.L.r P.L.s P.L.v P.L.d x * ((x - P.L.s) / (x - P.L.u)) := by
  have hs := sub_pos.mpr (P.L.sv.trans hx)
  rw [tilt,fraction,tilt,fraction]
  field_simp

theorem raised :
    pivot P.O P.D P.C P.U P.H < pivot P.O P.D P.C P.U P.K := by
  rw [H,K,P.project P.L.vh,P.project P.vB,P.shift_id P.L.vh,P.shift_id P.vB]
  apply mul_lt_mul_of_pos_left _ P.factor_pos
  have ht := (SplitGain.change P.L.rp.le P.L.rc P.L.cs P.L.sv P.L.vd P.dB).1
  have hm : (P.L.h - P.L.s) / (P.L.h - P.L.u) < (P.L.B - P.L.s) / (P.L.B - P.L.u) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr (P.L.uv.trans P.L.vh))
      (sub_pos.mpr (P.L.uv.trans P.vB))]
    linarith only [mul_pos (sub_pos.mpr P.Bh) (sub_pos.mpr P.L.su)]
  exact mul_lt_mul P.shift_B hm.le
    (div_pos (sub_pos.mpr (P.L.sv.trans P.L.vh)) (sub_pos.mpr (P.L.uv.trans P.L.vh))) ht.le

end View

end
end SPR.N9.Beam

