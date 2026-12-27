import SPR.N9.Quartet.Spread

/-!
# Both bounds for the distance from the last lower contact
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)

open Plot

include F

theorem middle : L.m + L.v < 2 * L.y := by
  have h := F.compare
  have hj : (L.l - L.y) / (L.l - L.v) < 1 :=
    (div_lt_one (sub_pos.mpr L.vl)).mpr (sub_lt_sub_left L.vy _)
  have he := h.trans hj
  rw [←mul_div_assoc,div_lt_one (sub_pos.mpr L.vm)] at he
  linarith only [he]

theorem short : L.m * rate L < 1 := by
  rw [rate,←mul_div_assoc,div_lt_one (mul_pos L.ypos (sub_pos.mpr L.vm))]
  linarith only [mul_lt_mul_of_pos_left F.middle L.mpos,
    mul_pos (sub_pos.mpr L.ym) L.vpos]

theorem early_rate : rate L < I.g₀ + 1 / (I.W - L.v) := by
  have hp := L.wp.trans I.wW
  have hv := sub_pos.mpr (L.vp.trans I.pW)
  have ht : rate L < I.g₀ + 1 / I.W := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [mul_add,mul_one_div,div_self hp.ne']
    linarith only [I.paid,F.short]
  exact ht.trans (add_lt_add_right (one_div_lt_one_div_of_lt hv (sub_lt_self _ L.vpos)) _)

theorem outer : (L.m - L.y) / L.y < L.m / L.l := by
  obtain ⟨R⟩ := P.roots
  have hs := ((F.early_rate.trans R.higher).trans
    (lt_add_of_pos_right _ (one_div_pos.mpr (sub_pos.mpr (L.vp.trans I.pZ))))).trans R.toll
  have hh : (L.m - L.y) / L.y < (L.m - L.v) / (L.l - L.v) := by
    rw [rate,one_div,div_lt_iff₀ (mul_pos L.ypos (sub_pos.mpr L.vm))] at hs
    rw [div_lt_iff₀ L.ypos,div_eq_mul_inv]
    linarith only [hs]
  refine hh.trans ?_
  rw [div_lt_div_iff₀ (sub_pos.mpr L.vl) L.lp]
  linarith only [mul_pos (sub_pos.mpr (L.mp.trans L.pl)) L.vpos]

theorem third : 2 * L.m < 3 * L.y := by
  have h : 2 * ((L.m - L.y) / L.y) < 1 := by linarith only [F.inner,F.outer]
  rw [← mul_div_assoc,div_lt_one L.ypos] at h
  linarith only [h]

end Shape

end
end SPR.N9.Quartet

