import SPR.N8.Raw12.Move

/-!
# Using the gain on the actual third contact
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem gain_b (h : Second B) : B.W B.b < B.G := by
  have hx := H.xp.trans h.pb
  exact H.gain_long ⟨hx.le, H.bi⟩ h.pb.le
    (by linarith only [hx, H.long_ξ (h.pb.trans H.bs).le])

theorem upper_b (h : Second B) :
    B.G / B.W B.b * (B.b * (B.b - B.c) * (B.b - B.ξ) * (B.A - B.b)) =
      (B.b - B.r) * (B.s - B.b) * (B.b - B.ρ) * (B.b - B.π) * B.far B.b := by
  have h₁ := sub_pos.mpr (H.bi.trans H.ih)
  have h₂ := sub_pos.mpr (H.bi.trans H.il)
  have h₃ := sub_pos.mpr (H.bi.trans H.iY)
  have h₄ := sub_pos.mpr (H.bi.trans H.iO)
  have h₅ := sub_pos.mpr (H.bi.trans H.id')
  have h₆ := sub_pos.mpr (H.bi.trans H.ij)
  have h₇ := sub_pos.mpr (H.bi.trans H.iN)
  have he := h.atB
  unfold Frame.K Frame.X Frame.C Frame.F Frame.plus at he
  unfold Frame.W Frame.far
  field_simp
  linarith only [he]

theorem charge_b (h : Second B) :
    (B.b - B.z) * (B.b - B.c) * (B.b - B.ξ) * (B.i - B.b) <
      (B.b - B.r) * (B.s - B.b) * (B.b - B.ρ) * (B.b - B.π) * B.far B.b := by
  have hc := sub_pos.mpr (H.cp.trans h.pb)
  have hx := sub_pos.mpr (H.xp.trans h.pb)
  have ha := sub_pos.mpr (H.bi.trans H.iA)
  have hp := mul_pos (mul_pos (mul_pos H.bp hc) hx) ha
  rw [← H.upper_b h]
  refine lt_trans ?_ (lt_mul_of_one_lt_left hp ((one_lt_div
    (H.W_pos H.bi.le)).mpr (H.gain_b h)))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_self _ H.z0)
      hc.le) hx.le) (sub_pos.mpr H.bi).le)
    (mul_lt_mul_of_pos_left (sub_lt_sub_right H.iA _) (mul_pos (mul_pos H.bp hc) hx))

theorem s_cap : (B.s - B.ξ) * (B.i - B.r) < (B.i - B.ξ) * (B.c - B.r) := by
  have h := H.high_of_cross H.cross_i
  rw [Frame.U, one_lt_div (mul_pos (sub_pos.mpr H.ci) (sub_pos.mpr H.ξi))] at h
  linarith only [h]

end Valid

end
end SPR.N8.Data33
