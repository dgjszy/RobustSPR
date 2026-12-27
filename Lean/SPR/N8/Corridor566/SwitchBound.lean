import SPR.N8.Corridor566.Speed
import SPR.N8.Corridor566.Two

/-!
# Strict bounds on the two late root ratios
-/

namespace SPR.N8.Corridor566

noncomputable section

namespace Scene
variable (D : Scene)

theorem up_inc {a b : ℝ} (ha : a < b) (hb : b < 1) : D.up a < D.up b := by
  rw [up, up, div_lt_div_iff₀ (sub_pos.mpr (ha.trans hb)) (sub_pos.mpr hb)]
  linarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr D.ws)]

theorem up_s : D.s < D.up D.a := by
  simpa [up] using D.up_inc D.ap D.aw

theorem up_eq {a : ℝ} (ha : a < 1) : D.up a = 1 + (D.s-1)*(1/(1-a)) := by
  have hp := sub_pos.mpr ha
  unfold up
  field_simp
  ring

theorem down_eq {y : ℝ} (hy : D.s < y) : D.down y = 1 - (D.s-1)*(1/(y-1)) := by
  have hp := sub_pos.mpr (D.ws.trans hy)
  unfold down
  field_simp
  ring

namespace Valid

variable {D : Scene} (V : D.Valid)

include V

theorem basic :
    D.up D.a * D.up D.b * (D.down D.m / D.down D.d) < D.up D.c := by
  have hd := D.down_pos D.sd
  have hc := D.up_pos D.cw
  have ha := D.up_pos D.aw
  have hb := D.up_pos D.bw
  have ht := D.up_inc D.ηb D.bw
  have he := D.up_pos D.ηw
  have hs := D.sp
  have h₁ := D.up_s
  have hh : (D.up D.a)^2 * (D.up D.b)^2 * D.down D.m <
      D.up D.a * D.up D.c * D.up D.b * D.down D.d :=
    V.bound.trans (by gcongr)
  field_simp at hh ⊢
  exact hh

theorem two_m : D.down D.m / D.down D.d < 2 := by
  have hd := D.down_pos D.sd
  have hm := D.down_pos (D.sx.trans D.xm)
  have hl := D.down_inc D.sd (D.dx.trans D.xm)
  have hy : D.down D.m < 1 :=
    (div_lt_one (sub_pos.mpr (D.wn.trans D.nm))).mpr (sub_lt_sub_left D.ws D.m)
  have hk : D.down D.m - D.down D.d < 1-1/(D.down D.m / D.down D.d) := by
    rw [one_div, inv_div]
    apply lt_of_mul_lt_mul_right _ hm.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hm.ne']
    linarith only [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hy)]
  apply two (D.ws.trans D.up_s) (D.up_inc D.ab D.bw) V.basic
  have hs := D.up_s
  rw [D.up_eq D.aw] at hs
  rw [D.down_eq (D.sx.trans D.xm), D.down_eq D.sd] at hk
  have hh := mul_lt_mul_of_pos_left V.switch_slope (sub_pos.mpr D.ws)
  rw [D.up_eq D.cw, D.up_eq D.aw, D.up_eq D.bw, D.down_eq (D.sx.trans D.xm), D.down_eq D.sd]
  rw [show 2/(1-D.a) = 2*(1/(1-D.a)) by ring, show 2/(1-D.b) = 2*(1/(1-D.b)) by ring] at hh
  linarith only [hh, hk, hs]

theorem two_n : D.down D.n / D.down D.d < 2 :=
  (div_lt_div_of_pos_right (D.down_inc (D.sx.trans D.xn) D.nm)
    (D.down_pos D.sd)).trans V.two_m

end Valid
end Scene

end
end SPR.N8.Corridor566
