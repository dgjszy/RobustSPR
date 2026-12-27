import SPR.N8.Raw12.Move

/-!
# The first two prices before changing the length unit
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem early_z : B.price B.z * ((B.c - B.z) * (B.η - B.z)) = (B.r - B.z) * (B.s - B.z) := by
  have h₁ := sub_pos.mpr H.zi
  have h₂ := sub_pos.mpr (H.zi.trans H.ih)
  have h₃ := sub_pos.mpr (H.zi.trans H.il)
  have h₄ := sub_pos.mpr H.zY
  have h₅ := sub_pos.mpr (H.zi.trans H.iO)
  have h := H.atZ
  unfold Frame.S Frame.X Frame.C Frame.minus Frame.L at h
  unfold Frame.price
  field_simp
  linarith only [h]

theorem charge_z :
    B.charge B.z * B.unitᵢ * ((B.c - B.z) * (B.η - B.z)) <
      (B.r - B.z) * (B.s - B.z) * (B.i - B.z) := by
  have h := mul_lt_mul_of_pos_right (H.charge_step H.zη)
    (mul_pos (sub_pos.mpr H.zc) (sub_pos.mpr H.zη))
  rw [mul_right_comm (B.price B.z), H.early_z] at h
  exact h

theorem early_a : B.price B.a * (B.i - B.a) * ((B.c - B.a) * (B.η - B.a)) * B.a =
    (B.a - B.r) * (B.s - B.a) * (B.ρ - B.a) * (B.π - B.a) * B.far B.a := by
  have h₁ := sub_pos.mpr H.ai
  have h₂ := sub_pos.mpr (H.ai.trans H.ih)
  have h₃ := sub_pos.mpr (H.ai.trans H.il)
  have h₄ := sub_pos.mpr (H.ai.trans H.iY)
  have h₅ := sub_pos.mpr (H.ai.trans H.iO)
  have h := H.atA
  unfold Frame.P Frame.X Frame.C Frame.minus Frame.F at h
  unfold Frame.price Frame.far
  field_simp
  linarith only [h]

theorem charge_a :
    B.charge B.a * B.unitᵢ * ((B.c - B.a) * (B.η - B.a)) * (B.a - B.z) <
      (B.a - B.r) * (B.s - B.a) * (B.ρ - B.a) * (B.π - B.a) * B.far B.a := by
  rw [← H.early_a]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ (sub_pos.mpr H.za))
    (mul_le_mul_of_nonneg_left (sub_le_self _ H.z0) ?_)
  · exact mul_lt_mul_of_pos_right (H.charge_step H.aη)
      (mul_pos (sub_pos.mpr H.ac) (sub_pos.mpr H.aη))
  · have h : 0 < (B.a - B.r) * (B.s - B.a) * (B.ρ - B.a) * (B.π - B.a) * B.far B.a :=
      mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr H.ra) (sub_pos.mpr (H.ab.trans H.bs)))
        (sub_pos.mpr H.ar)) (sub_pos.mpr H.aπ)) (H.far_pos H.ai)
    rw [← H.early_a] at h
    exact (pos_of_mul_pos_left h H.ap.le).le

end Valid

end
end SPR.N8.Data33
