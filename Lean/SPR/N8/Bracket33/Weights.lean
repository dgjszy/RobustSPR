import SPR.N8.Bracket33.Lower

/-!
# The two weights whose combination eliminates the unknown pole
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem gz : R.g < R.z := sub_lt_sub_left H.h1 _
theorem zE : R.z < R.E := sub_lt_sub_left H.v1 _
theorem gE : R.g < R.E := H.gz.trans H.zE
theorem PD : R.P < R.D := sub_lt_sub_right H.pδ _
theorem DQ : R.D < R.Q := sub_lt_sub_right H.dq _

theorem split_z :
    R.z = R.E * ((R.z - R.g) / (R.E - R.g)) + R.m * (R.g / (R.E - R.g)) := by
  have he := sub_pos.mpr H.gE
  field_simp
  unfold Frame.z Frame.E Frame.m
  ring

end Valid

namespace Test

variable {R : Frame} (T : Test R) (H : Valid R)

include H

theorem Zpos (hx : 0 < T.e - 1 + T.X) : 0 < T.Z := by
  have hp := div_pos (mul_pos (sub_pos.mpr H.gz) hx)
    (mul_pos (add_pos H.Pp H.zp) (add_pos H.Qp H.zp))
  have hh := hp.trans (T.at_one H)
  rw [lt_div_iff₀ (mul_pos (add_pos H.Pp H.Ep) (add_pos H.Qp H.Ep)), zero_mul] at hh
  exact pos_of_mul_pos_right hh (sub_pos.mpr H.gE).le

theorem first (hx : 0 < T.e - 1 + T.X) :
    (R.z - R.g) / (R.E - R.g) <
      T.Z / (T.e - 1 + T.X) * ((R.P + R.z) / (R.P + R.E)) * ((R.Q + R.z) / (R.Q + R.E)) := by
  have he := sub_pos.mpr H.gE
  have hp := H.Pp
  have hq := H.Qp
  have hE := H.Ep
  have hz := H.zp
  have h := T.at_one H
  field_simp at h ⊢
  linarith only [h]

theorem seventh {u : ℝ} (hu : 0 < u)
    (hy : u * R.priceY ≤ (R.y - T.e + T.J R.y) / (R.p - R.y)) :
    R.g * (u * R.base) * (R.D / R.P) / R.Q <
    (R.E - R.g) * T.Z / ((R.P + R.E) * (R.Q + R.E)) := by
  have he := sub_pos.mpr H.hy
  have h₁ := mul_lt_mul_of_pos_left H.lower_y hu
  have h₂ := mul_le_mul_of_nonneg_left hy he.le
  have h₃ : R.g * (u * R.base) * (R.D / R.P) <
      (R.y - R.h) * ((R.y - T.e + T.J R.y) / (R.p - R.y)) := by linarith only [h₁, h₂]
  have hq : R.q - R.y < R.Q := sub_lt_sub_left H.ny _
  apply lt_trans _ (T.at_y H)
  rw [div_mul_eq_div_div, mul_div_assoc (R.y - R.h)]
  exact div_lt_div₀ h₃ hq.le
    ((mul_pos (mul_pos H.gp (mul_pos hu H.base_pos)) (div_pos H.Dp H.Pp)).trans h₃).le
    (sub_pos.mpr H.yq)

theorem second {u : ℝ} (hu : 0 < u)
    (hy : u * R.priceY ≤ (R.y - T.e + T.J R.y) / (R.p - R.y)) :
    R.g / (R.E - R.g) <
      T.Z / (u * R.base * R.D) * (R.P / (R.P + R.E)) * (R.Q / (R.Q + R.E)) := by
  have he := sub_pos.mpr H.gE
  have hp := H.Pp
  have hq := H.Qp
  have hE := H.Ep
  have hd := H.Dp
  have hb := H.base_pos
  have h := T.seventh H hu hy
  field_simp at h ⊢
  linarith only [h]

end Test

end
end SPR.N8.Tail33
