import SPR.N9.Fall.Secant

/-!
# The shared price of each allowed replacement
-/

namespace SPR.N9.Fall

noncomputable section


open Polynomial Bands Normal Ratio

namespace Frame

variable (F : Frame)


def Y := (F.c-F.a)/(F.s-F.a)

theorem Yp : 0 < F.Y := div_pos (sub_pos.mpr F.ac) (sub_pos.mpr F.as)

theorem Ylt : F.Y < 1 := by
  rw [Y,div_lt_one (sub_pos.mpr F.as)]
  exact sub_lt_sub_right F.cs _

def Ceiling : Prop := F.gain * (F.a*F.Y) < (F.a-F.r)*F.J F.a

variable {F} {e : ℝ}

theorem Pole.lower (he : F.Pole e) (u : Pin F.D 3 false) (h : F.Falls) :
    (F.v-F.r)*(u.t-e)*F.J e < F.gain * e * (F.c-e) := by
  have hu : F.s < u.t := u.left 3 (by decide) (by decide)
  have hv : u.t < F.v := (u.before false false 1 (by decide) (by decide)).trans F.iv
  have hk := he.high h hu hv
  have hb : F.tax e F.v - F.tax e u.t <
      (F.v-u.t)*(e*(F.c-e)/((F.v-e)*(u.t-e)*F.J e)) :=
    (he.make u.t hu hv).bridge F.dk F.kh hk
  have hh := (he.slope hu hv).trans (sub_lt_sub he.second (he.first u))
  rw [← mul_sub] at hh
  have ht := hh.trans (mul_lt_mul_of_pos_left hb F.gain_pos)
  rw [mul_left_comm F.gain] at ht
  have hn := lt_of_mul_lt_mul_left ht (sub_pos.mpr hv).le
  have hv' := sub_pos.mpr (he.le.trans_lt F.rv)
  have hu' := sub_pos.mpr (he.le.trans_lt (F.rs.trans hu))
  have hj := F.jp (he.le.trans_lt (F.rv.trans F.vd))
  field_simp at hn
  convert hn using 1
  ac_rfl

private theorem weight_lt (he : F.Pole e) :
    F.J F.a * (F.v-F.a) < F.J e * (F.v-e) := by
  have ha := he.le.trans_lt F.ra
  have hv := F.av.trans F.vd
  have hk := hv.trans F.dk
  have hh := hk.trans F.kh
  have h₀ := sub_pos.mpr hv
  have h₁ := sub_pos.mpr (ha.trans hv)
  have ht : (F.v-F.a)/(F.d-F.a) < (F.v-e)/(F.d-e) := by
    rw [div_lt_div_iff₀ h₀ h₁]
    linarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr F.vd)]
  have hm := mul_lt_mul (sub_lt_sub_left ha F.h) (sub_le_sub_left ha.le F.k)
    (sub_pos.mpr hk) (sub_pos.mpr (ha.trans hh)).le
  unfold J
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_div_assoc,mul_div_assoc]
  exact mul_lt_mul hm ht.le (div_pos (sub_pos.mpr F.av) h₀)
    (mul_pos (sub_pos.mpr (ha.trans hh)) (sub_pos.mpr (ha.trans hk))).le

theorem Pole.joint (he : F.Pole e) (u : Pin F.D 3 false) (h : F.Falls) (hc : F.Ceiling) :
    F.Y*F.a*(F.v-F.r)*(u.t-e)*(F.v-F.a) < (F.a-F.r)*(F.v-e)*(F.c-e)*e := by
  have ha := mul_pos F.ear.pos F.Yp
  have hv := sub_pos.mpr F.av
  have hr := sub_pos.mpr F.ra
  have hp := mul_pos he.pos (sub_pos.mpr (he.le.trans_lt F.rc))
  have h₁ := mul_lt_mul_of_pos_right (he.lower u h) (mul_pos ha hv)
  have h₂ := mul_lt_mul_of_pos_right (show F.gain * (F.a*F.Y) < _ from hc) (mul_pos hp hv)
  have h₃ := mul_lt_mul_of_pos_right (weight_lt he) (mul_pos hr hp)
  apply lt_of_mul_lt_mul_right _ (F.jp (he.le.trans_lt (F.rv.trans F.vd))).le
  linarith only [h₁,h₂,h₃]

end Frame

end
end SPR.N9.Fall

