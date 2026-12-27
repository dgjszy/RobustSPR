import SPR.N8.GainPrice33.LowGap
import SPR.N8.GainPrice33.HighGap
import SPR.N8.GainPrice33.Sixth

/-!
# Returning to the actual reserve and the common scale
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

theorem large_both (p : R.AtPi) (hz : 1 / 3 ≤ R.z) (hd : R.early) (b : Bool) :
    R.Large R.H R.m b := by
  cases b
  · exact H.large_transfer false hd hz (H.endpoint_price hd)
  rcases lt_or_ge (R.z + 2 * R.D) (8 / 9) with hu|hu
  · exact (mul_le_mul_of_nonneg_left (H.m_lt hd).le H.zp.le).trans
      (H.large_of_test hz hd hu p)
  apply H.large_transfer true hd hz
  exact (H.endpoint_price hd).trans (mul_le_mul_of_nonneg_right
    (H.triangle_or_pay hd hz hu) (add_nonneg (sq_nonneg R.C)
      (by unfold squareCost;positivity)))

theorem fee_large (p : R.AtPi) (hz : 1 / 3 ≤ R.z) (hd : R.early) :
    R.z * R.m ≤ R.H * R.b₀ * (R.C ^ 2 + R.C * R.Ω) := by
  obtain ⟨b, hb⟩ := pay_eq (R := R)
  rw [hb]
  apply le_trans (H.large_both p hz hd b)
  have he : squareCost R.H = R.i ^ 2 / 4 := by unfold squareCost Frame.H;ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (H.Ω_lower p))
    (mul_pos H.Hp (H.pay_pos b H.Hp)).le

theorem big_reserve :
    R.C * (R.V₀ - 1) + R.m * R.V₀ = R.m * R.frac := by
  have ho := H.Op
  have hc := H.Cp
  have hm := H.mp
  unfold V₀ unused frac Ω
  field_simp
  ring

theorem little_reserve :
    4 * R.z * R.D * R.C * (R.V₀ - 1) + R.m * R.C ^ 2 * R.V₀ =
      R.frac * (R.m * (R.C ^ 2 + (R.z - R.D) ^ 2 / (R.δ * (R.C + R.m)) * (R.C * R.Ω))) := by
  have hc := H.Cp
  have hm := H.mp
  have ho := H.Op
  have he := H.δp
  unfold V₀ unused frac
  have hw : R.O=R.δ + R.Ω := by unfold Ω;ring
  field_simp
  rw [hw, ← R.gain_C]
  simp only [Gain33.Scene.C, Frame.gainScene]
  ring

theorem early_price (p : R.AtPi) (hd : R.early) (hx : 1 ≤ R.χ 1) :
    R.V₀ * (1 + R.m * R.gainScene.price) ≤ R.M 1 := by
  apply le_trans _ (H.reserve_x hx).le
  have he : ¬ 1 ≤ (R.n + 1) * R.D := not_le.mpr hd
  rw [Gain33.Scene.price, R.gain_n, R.gain_C]
  change R.V₀ * (1 + R.m * (if 1 ≤ (R.n + 1) * R.D then _ else
    if R.z < 1 / 3 then R.C / (R.z * (4 * R.D)) else 1 / R.C)) ≤ _
  rw [if_neg he]
  have hz := H.zp
  have hc := H.Cp
  have hD := H.Dp
  split
  next h =>
    have hf := mul_le_mul_of_nonneg_left (H.fee_small p h hd) H.frac_pos.le
    rw [← H.little_reserve] at hf
    field_simp
    apply le_of_mul_le_mul_left _ hc
    linarith only [hf]
  next h =>
    have hf := mul_le_mul_of_nonneg_left (H.fee_large p (le_of_not_gt h) hd) H.frac_pos.le
    field_simp
    linarith only [hf, congrArg (fun t => R.z * t) H.big_reserve]

end Valid

end
end SPR.N8.Tail33
