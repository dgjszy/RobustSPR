import SPR.N8.High33.Frame

/-!
# Reserving the common fraction for the fifth and sixth observations
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

theorem sum_premium : R.m * R.tA <
    R.Y - 1 + (1 - R.A) * R.b 1 * (R.C / R.z) := by
  have hb := H.bpos one_pos
  have ha := sub_pos.mpr H.A1
  have hz := H.zp
  have hd := H.δp
  have hc := H.Cp
  have h₁ : R.C / (R.z * R.δ) * (R.z * (R.k - 1)) < R.Y - 1 := by
    apply lt_trans _ (sub_lt_sub_right H.kY 1)
    have hk := sub_pos.mpr H.k1
    field_simp
    exact sub_lt_self R.δ one_pos
  have h₂ : R.C / (R.z * R.δ) * ((1 - R.A) * (R.N * R.b 1)) <
      (1 - R.A) * R.b 1 * (R.C / R.z) := by
    field_simp
    exact H.Nd
  unfold tA
  linarith only [mul_lt_mul_of_pos_left H.unit_pay (div_pos hc (mul_pos hz hd)), h₁, h₂]

theorem premium_v : R.premium < (R.O - R.v) / (R.N - R.v) := by
  have hn := sub_pos.mpr H.vN
  have hv := sub_pos.mpr (H.vN.trans H.Nd)
  rw [premium, show R.C + R.m = R.δ - R.v by unfold C m;ring, Ω]
  field_simp
  linarith only [mul_pos (sub_pos.mpr H.Nd) (sub_pos.mpr H.vO)]

theorem premium_x : R.premium * R.C < R.O - 1 := by
  have hc := H.Cp
  have hm := H.mp
  have hh := H.Ωpos
  rw [premium, show R.O - 1=R.C + R.Ω by unfold C Ω;ring]
  field_simp
  linarith only [mul_pos hm hh]

end Valid

end
end SPR.N8.Tail33
