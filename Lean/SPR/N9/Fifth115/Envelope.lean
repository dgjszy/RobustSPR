import SPR.N9.Fifth115.Minimum

/-!
# The three early ratios around v and the two monotone late ratios
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Fifth115
variable {D : Frame} (F : D.Fifth)

def alpha := (F.v-D.α)/F.v
def eta := (F.v-D.s)/(F.v-D.η)
def firstRatio := (D.β-D.r)/(D.β-D.c)

def base := F.alpha*F.eta*(firstRatio (D := D))

theorem ev : D.η < F.v := D.ηb.trans (D.bc.trans F.cv)
theorem cb : D.c < D.β := D.cs.trans D.sβ'
theorem av : D.α < F.v := D.ατ.trans F.tv

theorem base_pos : 0 < F.base := mul_pos (mul_pos
  (div_pos (sub_pos.mpr F.av) F.vp) (div_pos (sub_pos.mpr F.sv) (sub_pos.mpr F.ev)))
  (div_pos (sub_pos.mpr (D.rs'.trans D.sβ')) (sub_pos.mpr (cb (D := D))))

theorem base_lt : F.base < D.orderCost D.x := by
  have ha : F.alpha < (D.x-D.α)/D.x := by
    rw [alpha,div_lt_div_iff₀ F.vp (F.vp.trans F.vx)]
    linarith only [mul_pos D.αp (sub_pos.mpr F.vx)]
  have he : F.eta < (D.x-D.s)/(D.x-D.η) := by
    rw [eta,div_lt_div_iff₀ (sub_pos.mpr F.ev) (sub_pos.mpr (F.ev.trans F.vx))]
    linarith only [mul_pos (sub_pos.mpr (D.ηb.trans (D.bc.trans D.cs))) (sub_pos.mpr F.vx)]
  have hb : (firstRatio (D := D)) < (D.x-D.r)/(D.x-D.c) := by
    rw [firstRatio,div_lt_div_iff₀ (sub_pos.mpr (cb (D := D))) (sub_pos.mpr (F.cv.trans F.vx))]
    linarith only [mul_pos (sub_pos.mpr (D.ra.trans (D.ab'.trans D.bc))) (sub_pos.mpr D.xβ)]
  have ha' : 0 < F.alpha := div_pos (sub_pos.mpr F.av) F.vp
  have he' : 0 < F.eta := div_pos (sub_pos.mpr F.sv) (sub_pos.mpr F.ev)
  have hb' : 0 < (firstRatio (D := D)) := div_pos (sub_pos.mpr (D.rs'.trans D.sβ')) (sub_pos.mpr (cb (D := D)))
  have hu := mul_lt_mul ha he.le he' (ha'.trans ha).le
  refine (mul_lt_mul hu hb.le hb' ((mul_pos ha' he').trans hu).le).trans_eq ?_
  unfold orderCost oddEntry
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end SPR.N9.Twelve.Frame.Fifth
