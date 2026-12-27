import SPR.N8.Exposure33.Pair
import SPR.N8.Exposure33.Rise
import SPR.N8.Exposure33.Secant

/-!
# Common secant direction at every late point
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem U_sec (hl : 2 * (B.c + B.ξ) ≤ 3 * B.s) {u t : ℝ} (hu : B.s < u) (h : u ≤ t) :
    B.U t / B.U u - 1 ≤ B.sec u t := by
  have ht := hu.trans_le h
  have h₁ := sub_pos.mpr (H.rs.trans hu)
  have h₂ := sub_pos.mpr hu
  have h₃ := sub_pos.mpr (H.xs.trans ht)
  have h₄ := sub_pos.mpr (H.cs.trans ht)
  have h₅ := sub_nonneg.mpr h
  have h₆ := sub_pos.mpr ht
  have hu' := H.sp.trans hu
  have ht' := H.sp.trans ht
  have hm : 0 < t + u - B.s := by linarith only [ht', hu]
  rw [H.U_delta hu h]
  apply le_trans (mul_le_mul_of_nonneg_left (H.U_numer hu h) (by positivity))
  rw [Frame.sec]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (H.U_denom hl hu h)
    (mul_nonneg (mul_nonneg h₅ hm.le) H.g₀p.le)]

theorem sparse_angle (he : B.π ≤ B.s) (hl : 2 * (B.c + B.ξ) ≤ 3 * B.s)
    {u t : ℝ} (hu : B.A < u) (h : u ≤ t) : B.φ t ≤ B.φ u := by
  have hs := H.above_A hu
  have hb : B.U t / B.U u ≤ B.model u / B.model t := by
    linarith only [H.U_sec hl hs h, H.model_sec hu h]
  rw [div_le_div_iff₀ (H.Upos hs) (one_pos.trans (H.model_gt (hu.trans_le h)))] at hb
  rw [Frame.φ, Frame.φ, H.change_eq hu, H.change_eq (hu.trans_le h), ← mul_assoc, ← mul_assoc]
  rw [mul_comm (B.model u)] at hb
  exact mul_le_mul hb (H.change_mono he hu h) (H.change_pos he (hu.trans_le h)).le
    (mul_pos (H.Upos hs) (one_pos.trans (H.model_gt hu))).le

/-- Unshifted angle on all late pairs, including equality of the early poles. -/
theorem φ_mono (he : B.π ≤ B.s) {u t : ℝ} (hu : B.n ≤ u) (h : u ≤ t) :
    B.φ t ≤ B.φ u := by
  rcases le_or_gt (2 * (B.c + B.ξ)) (3 * B.s) with hl|hl
  · exact H.sparse_angle he hl (H.An.trans_le hu) h
  · exact H.dense_angle he hl hu h

theorem turn_ξ (he : B.π ≤ B.s) :
    B.turn B.ξ B.q ≤ B.turn B.ξ B.p := by
  have hn := H.ny.trans (H.yj.trans H.jp)
  have hp := H.pN.trans (H.Nd.trans H.dq)
  have hs := H.ξi.trans (H.in'.trans hn)
  have ht : B.q / (B.q - B.ξ) ≤ B.p / (B.p - B.ξ) := by
    rw [div_le_div_iff₀ (sub_pos.mpr (hs.trans hp)) (sub_pos.mpr hs)]
    linarith only [mul_pos H.ξp (sub_pos.mpr hp)]
  exact mul_le_mul ht (sub_le_sub_right (H.φ_mono he hn.le hp.le) _)
    (sub_pos.mpr (H.φ_gt (H.An.trans (hn.trans hp)))).le
    (div_pos H.pp (sub_pos.mpr hs)).le

end Valid

end
end SPR.N8.Data33
