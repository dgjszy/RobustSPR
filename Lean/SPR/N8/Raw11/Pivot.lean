import SPR.N8.Raw11.Disorder
import SPR.N8.Tilt11.Frame

/-!
# Realizing the inverted pair on the same translated tail
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem U_norm {t : ℝ} (ht : (B.tail B.ξ).v ≤ t) :
    (B.tail B.ξ).U t = 1 + B.M / B.scale B.ξ * (t - B.atCoord B.ξ B.cross)/
      (t * (t - B.atCoord B.ξ B.c)) := by
  have hs := H.scale_pos H.pivot_ξ
  have hv := (div_le_iff₀ hs).mp (show (B.v - B.ξ) / B.scale B.ξ ≤ t from ht)
  have hp : B.v ≤ B.back B.ξ t := by unfold Frame.back;linarith only [hv]
  have h₁ := sub_pos.mpr ((H.cv).trans_le hp)
  have h₂ := sub_pos.mpr ((H.ξv).trans_le hp)
  change B.U (B.back B.ξ t) = _
  rw [H.unit_cross ((H.si.trans H.iv).trans_le hp)]
  have he (a : ℝ) : t - B.atCoord B.ξ a = (B.back B.ξ t - a) / B.scale B.ξ := by
    unfold Frame.atCoord Frame.back
    field_simp
    ring
  have hh : (B.back B.ξ t - B.ξ) / B.scale B.ξ = t := by
    rw [Frame.back, add_sub_cancel_left, mul_div_cancel_left₀ _ hs.ne']
  rw [he, he]
  conv_rhs => arg 2;arg 2;arg 1;rw [← hh]
  rw [ratio _ _ _ _ _ hs]
  ring

theorem paid_half (h : First B) :
    (B.tail B.ξ).β * (B.M / B.scale B.ξ - (B.tail B.ξ).o) ≤ (B.tail B.ξ).T / 2 := by
  have hr : 2 * (B.r - B.z) < B.ρ := by linarith only [H.z0, (H.weak_distances h).1, H.ar]
  have hs := H.scale_pos H.pivot_ξ
  change B.G / B.W B.ξ * (B.M / B.scale B.ξ - B.shift / B.scale B.ξ) ≤
    B.ρ * B.π / B.scale B.ξ ^ 2 / 2
  rw [← sub_div, ← mul_div_assoc, le_div_iff₀ (by norm_num : (0:ℝ) < 2), div_mul_eq_mul_div,
    div_le_div_iff₀ hs (sq_pos_of_pos hs)]
  have hv : B.G / B.W B.ξ * (B.M - B.shift) * B.scale B.ξ * 2 < B.ρ * B.π := by
    linarith only [H.M_width, mul_lt_mul_of_pos_right hr H.πp]
  linarith only [mul_lt_mul_of_pos_right hv hs]

theorem f_last : (B.tail B.ξ).B + (B.tail B.ξ).T/
    ((B.tail B.ξ).q + (B.tail B.ξ).τ) < (B.tail B.ξ).i := by
  have hs := H.scale_pos H.pivot_ξ
  have hp := H.qp
  simp only [Frame.tail, Frame.atCoord, ← add_div, sub_add_cancel, Frame.prod, Frame.gap]
  field_simp
  linarith only [mul_pos (sub_pos.mpr H.xp) hp,
    mul_pos H.ρp (sub_pos.mpr (H.pi.trans (H.in'.trans H.nδ |>.trans H.dq)))]

end Valid

end
end SPR.N8.Data33
