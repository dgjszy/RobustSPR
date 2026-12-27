import SPR.N9.FifthGain.RiseGeometry

/-!
# The early price bounds the lower fraction of the band

Cancel only strictly positive factors. The second contact supplies the
strict gain bound, the first contact controls its low product, and the
reverse peak supplies the sum bound for h.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free
variable (M : Face)

theorem second_short :
    fee M (b M) * b M * (c M - b M) * ((l M - b M) * (I M - b M)) <
      (b M - r M) * (s M - b M) * (h M - b M) * (P M - b M) := by
  have hg := (bz M).trans ((E M).ik.trans (E M).kg)
  have h₀ := sub_pos.mpr (bR M)
  have h₁ := sub_pos.mpr hg
  have hf := (inv_pos M).trans (fee_gt M (b_pos M).le (bz M))
  have hp := mul_pos (mul_pos (mul_pos hf (b_pos M)) (sub_pos.mpr (bc M)))
    (mul_pos (sub_pos.mpr ((bz M).trans (zl M))) (sub_pos.mpr ((bz M).trans (zI M))))
  have h₂ := mul_lt_mul (sub_lt_sub_right (Rη M) (b M)) (sub_le_sub_right (gk M).le (b M))
    h₁ (sub_pos.mpr ((bR M).trans (Rη M))).le
  apply lt_of_mul_lt_mul_right _ (mul_pos h₀ h₁).le
  refine (mul_lt_mul_of_pos_left h₂ hp).trans ?_
  simpa only [γ,atB,core,mul_assoc,mul_comm,mul_left_comm] using pay_b M

private theorem collapse {A X B H J P R Z D S : ℝ}
    (hx : 0 < X) (hb : 0 < B) (hj : 0 < J) (hp : 0 < P) (hr : 0 < R)
    (h₁ : A * B * D * X < J * H * P)
    (h₂ : H * R * R < 2 * Z * X) (h₃ : J * Z < B * S * R) :
    A * D * R < 2 * S * P := by
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos hb hx) hr).le
  linarith only [mul_lt_mul_of_pos_right h₁ (mul_pos hr hr),
    mul_lt_mul_of_pos_right h₂ (mul_pos hj hp),
    mul_lt_mul_of_pos_right h₃ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hx) hp)]

theorem second_cap (ht : lifted M) :
    fee M (b M) * (c M - b M) * (z M - b M) <
      2 * (s M - c M) * (P M - b M) := by
  have hi := mul_pos (sub_pos.mpr ((bz M).trans (zl M))) (sub_pos.mpr ((bz M).trans (zI M)))
  have hp := sub_pos.mpr ((bR M).trans (E M).rs)
  have hv := mul_pos (sub_pos.mpr (rb M)) (sub_pos.mpr (b_s M))
  have hd := high_bound M
  rw [mul_assoc (2 * z M)] at hd
  exact collapse hi (b_pos M) hv hp (sub_pos.mpr (bz M))
    (second_short M) hd (early_product M ht)

theorem fraction (ht : lifted M) :
    (c M - b M) * ((z M - P M) * (z M - P M)) <
      2 * P M * z M * (P M - b M) := by
  have hp := (bR M).trans (E M).rs
  have h₀ : 0 < z M := (E M).ip
  have hf := (inv_pos M).trans (fee_gt M (b_pos M).le (bz M))
  have hc := sub_pos.mpr (bc M)
  have h₁ := mul_lt_mul (early_floor M) (sub_le_sub_left hp.le (z M))
    (sub_pos.mpr (E M).si) (mul_pos hf h₀).le
  linarith only [mul_lt_mul_of_pos_left h₁ hc,
    mul_lt_mul_of_pos_right (second_cap M ht) h₀,
    mul_lt_mul_of_pos_right (gap_small M ht) (mul_pos h₀ (sub_pos.mpr hp))]

/-- When P is in the first eighth, c must be in the lower third of (R,P). -/
theorem lower_third (ht : lifted M) (hs : 8 * P M ≤ z M) :
    3 * (c M - R M) < P M - R M := by
  have hp := P_pos M
  have h₀ : 0 < z M := (E M).ip
  have he : 6 * P M * z M < (z M - P M) * (z M - P M) := by
    linarith only [mul_le_mul_of_nonneg_right hs h₀.le,sq_pos_of_pos hp]
  have h₁ : 3 * (c M - b M) < P M - b M := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hp h₀).le
    linarith only [fraction M ht,mul_lt_mul_of_pos_left he (sub_pos.mpr (bc M))]
  linarith only [h₁,bR M]

end SPR.N9.FifthGain
end
