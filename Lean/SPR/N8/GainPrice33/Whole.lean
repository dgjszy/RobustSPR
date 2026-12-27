import SPR.N8.GainPrice33.Price

/-!
# The price on both sides of the odd threshold
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem floor_fee :
    (R.n ^ 2 + R.n + 1) / (2 * R.n + 1) ≤ R.floor := by
  have hn := H.np
  have hz := H.zp
  have hm := H.mp
  have hp : 0 < 2 * R.n + 1 := by positivity
  apply le_min
  · rw [div_le_iff₀ hp]
    linarith only [mul_pos (sub_pos.mpr H.n1) (add_pos hn one_pos)]
  · rw [div_le_div_iff₀ hp (by linarith only [H.sm]), Frame.s]
    field_simp
    rw [← R.n_eq]
    linarith only [mul_pos (sub_pos.mpr H.m1)
      (show 0 < R.m * (R.z ^ 2 + 3 * R.z + 3) + R.z * (R.z + 1) * (R.z + 2) by positivity)]

theorem whole_price (p : R.AtPi) (hx : 1 ≤ R.χ 1) :
    R.V₀ * (1 + R.m * R.gainScene.price) ≤ R.M 1 := by
  by_cases hd : R.early
  · exact H.early_price p hd hx
  have he : 1 ≤ (R.n + 1) * R.gainScene.D := le_of_not_gt hd
  have hf : R.gainScene.price = R.C / (R.z * R.δ) * ((R.n ^ 2 + R.n + 1) / (2 * R.n + 1)) := by
    rw [Gain33.Scene.price, Gain33.Scene.f, R.gain_n, if_pos he, R.gain_C, R.gain_δ]
    change R.C * (R.n ^ 2 + R.n + 1) / (R.z * ((2 * R.n + 1) * R.δ)) = _
    rw [div_mul_div_comm]
    ring
  apply le_trans _ (H.x_price hx)
  rw [hf]
  have hb := div_pos H.Cp (mul_pos H.zp H.δp)
  have hn := H.np
  have hm := H.mp
  have hc := H.Cp
  have hz := H.zp
  have hδ := H.δp
  apply le_trans (mul_le_of_le_one_left (by positivity) H.V₀_lt.le)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left H.floor_fee hb.le) hm.le)

end Valid

end
end SPR.N8.Tail33
