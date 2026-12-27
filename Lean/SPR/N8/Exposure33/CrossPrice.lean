import SPR.N8.Exposure33.FirstBound

/-!
# Charging the early rational factor to the odd shift and the even product
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem beta_step :
    B.Y - B.π < B.G / B.W B.ξ * (B.Y - B.ξ) := by
  have h := (one_lt_div (H.W_pos H.pi.le)).mpr H.gain_pi
  exact (lt_mul_of_one_lt_left (sub_pos.mpr (H.pi.trans H.iY)) h).trans (H.G_step H.xp H.pi.le)

theorem beta_base :
    (B.x - B.π) / (B.x - B.ξ) < B.G / B.W B.ξ := by
  have h := H.ξi.trans H.ix
  apply lt_trans _ ((div_lt_iff₀ (sub_pos.mpr (h.trans H.xY))).mpr H.beta_step)
  rw [div_lt_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr (h.trans H.xY))]
  linarith only [mul_pos (sub_pos.mpr H.xp) (sub_pos.mpr H.xY)]

theorem beta_gap : (B.tail B.ξ).H + (B.tail B.ξ).B < (B.tail B.ξ).β := by
  apply lt_trans _ H.beta_base
  change 1 - (B.i - B.ξ) / B.scale B.ξ + B.gap / B.scale B.ξ < (B.x - B.π) / B.scale B.ξ
  have hs := H.scale_pos H.pivot_ξ
  field_simp
  unfold Frame.scale Frame.gap
  linarith only [H.ρp]

theorem M_price :
    B.G / B.W B.ξ * (B.M - B.shift) * (B.Y - B.ξ) < (B.r - B.z) * B.π := by
  have h₀ : (B.M - B.shift + (B.r - B.z)) * (B.s - B.z) < (B.c - B.z) * (B.η - B.z) := by
    unfold Frame.M Frame.shift
    linarith only [mul_pos (sub_pos.mpr H.cs) (sub_pos.mpr (H.ex.trans H.xs))]
  have hx := sub_pos.mpr (H.ξi.trans H.iY)
  have h₁ := mul_lt_mul_of_pos_left h₀ (mul_pos (div_pos H.Gp (H.W_pos H.ξi.le)) hx)
  have h₂ := mul_lt_mul_of_pos_right H.beta_step
    (mul_pos (sub_pos.mpr H.zr) (sub_pos.mpr H.zs))
  have h₃ := mul_pos (mul_pos (sub_pos.mpr H.zr) (sub_pos.mpr H.zs))
    (add_pos_of_nonneg_of_pos H.z0 H.shift_pos)
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr H.zs).le
  linarith only [h₁, h₂, h₃, H.move_first H.zξ H.ξi.le]

theorem M_width :
    B.G / B.W B.ξ * (B.M - B.shift) * B.scale B.ξ < (B.r - B.z) * B.π := by
  have ht := mul_pos (sub_pos.mpr H.zr) H.πp
  have hs := H.scale_pos H.pivot_ξ
  have hx : B.scale B.ξ < B.Y - B.ξ := sub_lt_sub_right H.xY _
  rcases le_or_gt (B.G / B.W B.ξ * (B.M - B.shift)) 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hs.le).trans_lt ht
  · exact (mul_lt_mul_of_pos_left hx h).trans H.M_price

end Valid

end
end SPR.N8.Data33
