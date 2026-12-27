import SPR.N9.Quartet.Harmonic

/-!
# Two last-distance estimates, one from the harmonic inequality
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Shape

variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)

include F

theorem compare :
    2 * ((L.m - L.y) / (L.m - L.v)) < (L.l - L.y) / (L.l - L.v) := by
  have hm := L.mp.trans L.pl
  have hb := I.βu.trans L.uv
  have hu := L.uv.trans L.vm
  have hl := L.uv.trans L.vl
  have hw := L.lw.trans I.wW
  have hp := div_pos (sub_pos.mpr (L.xy.trans L.ym)) (sub_pos.mpr (L.xy.trans L.yl))
  have hc := mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right F.twice (L.late L.vl)) hp
  rw [mul_div_assoc 2,← mul_assoc,mul_comm _ (2:ℝ),mul_assoc] at hc
  have h := lt_trans (mul_lt_mul_of_pos_left (I.cash hm) (by norm_num : (0:ℝ) < 2)) hc
  let a (t : ℝ) := (t - I.β) / (t - L.u) * (I.W - t)
  have eq {t : ℝ} (ht : L.y < t) :
      I.A t / L.U t = (t - L.x) * (a t * ((t - L.y) / (t - L.v))) := by
    unfold Plot.A Plot.a Frame.U Frame.V a
    have hh := sub_pos.mpr (L.vy.trans ht)
    have hk := sub_pos.mpr (L.uy.trans ht)
    field_simp
  rw [Plot.Zed,eq L.ym,eq L.yl,
    ← mul_assoc ((L.m - L.x) / (L.l - L.x)),
    div_mul_cancel₀ _ (sub_pos.mpr (L.xy.trans L.yl)).ne'] at h
  have hd : a L.l < a L.m := by
    have hr : (L.l - I.β) / (L.l - L.u) < (L.m - I.β) / (L.m - L.u) := by
      rw [div_lt_div_iff₀ (sub_pos.mpr hl) (sub_pos.mpr hu)]
      linarith only [mul_pos (sub_pos.mpr hm) (sub_pos.mpr I.βu)]
    exact (mul_lt_mul_of_pos_right hr (sub_pos.mpr hw)).trans
      (mul_lt_mul_of_pos_left (sub_lt_sub_left hm I.W)
        (div_pos (sub_pos.mpr (hb.trans L.vm)) (sub_pos.mpr hu)))
  apply lt_of_mul_lt_mul_left _ (mul_pos (sub_pos.mpr (L.xy.trans L.ym))
    (mul_pos (div_pos (sub_pos.mpr (hb.trans L.vm)) (sub_pos.mpr hu))
      (sub_pos.mpr I.mW))).le
  have hk := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hd
    (div_pos (sub_pos.mpr L.yl) (sub_pos.mpr L.vl))) (sub_pos.mpr (L.xy.trans L.ym))
  change (L.m - L.x) * a L.m * _ < (L.m - L.x) * a L.m * _
  linarith only [h,hk]

theorem inner : (L.m - L.y) / L.y < 1 - L.m / L.l := by
  have h := F.compare
  rw [←mul_div_assoc,div_lt_div_iff₀ (sub_pos.mpr L.vm) (sub_pos.mpr L.vl)] at h
  have ha : 2 * (L.m - L.y) < L.l - L.y := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr L.vl).le
    linarith only [h,mul_pos (sub_pos.mpr L.yl) (sub_pos.mpr (L.mp.trans L.pl))]
  have hl := L.lp
  have hy := L.ypos
  field_simp
  linarith only [h,mul_pos L.vpos (sub_pos.mpr ha)]

end Shape

end
end SPR.N9.Quartet

