import SPR.N8.Exposure33.Monotone
import SPR.N8.Exposure33.CrossPrice
import SPR.N8.High33.Shift

/-!
# Transporting the angle hypotheses to the pivot at ξ
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem M₁_physical : B.M / B.scale B.ξ ≤ (B.tail B.ξ).M₁ := by
  apply (H.tail_valid H.pivot_ξ).M₁_bound H.beta_gap
  change B.G / B.W B.ξ * (B.M / B.scale B.ξ - B.shift / B.scale B.ξ) ≤
    B.ρ * B.π / B.scale B.ξ ^ 2
  rw [← sub_div, ← mul_div_assoc, div_le_div_iff₀ (H.scale_pos H.pivot_ξ)
    (sq_pos_of_pos (H.scale_pos H.pivot_ξ))]
  have he : B.r - B.z < B.ρ := by linarith only [H.ra, H.ar, H.z0]
  have h₁ := H.M_width.trans (mul_lt_mul_of_pos_right he H.πp)
  linarith only [mul_lt_mul_of_pos_right h₁ (H.scale_pos H.pivot_ξ)]

theorem U_shift {t : ℝ} (hu : B.s < t) :
    B.U t < 1 + (B.M / B.scale B.ξ) / B.atCoord B.ξ t := by
  rw [H.unit_cross hu, Frame.atCoord, div_div_div_cancel_right₀ (H.scale_pos H.pivot_ξ).ne']
  apply add_lt_add_right
  rw [div_mul_eq_div_div]
  apply div_lt_div_of_pos_right _ (sub_pos.mpr (H.xs.trans hu))
  rw [div_lt_iff₀ (sub_pos.mpr (H.cs.trans hu))]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (H.cs.trans H.cross_gt) _) H.Mpos

theorem tail_angle {t : ℝ} (ha : B.A < t) :
    (B.tail B.ξ).U (B.atCoord B.ξ t) * (B.tail B.ξ).f (B.atCoord B.ξ t) = B.φ t := by
  rw [H.tail_U H.pivot_ξ, H.tail_f H.pivot_ξ ha]
  rfl

theorem angular_of_pairs (hp : B.φ B.q ≤ B.φ B.p) (hy : B.φ B.q ≤ B.φ B.y) :
    (B.tail B.ξ).Angular := by
  have p := H.pivot_ξ
  have ha := H.Ax.trans H.xy
  have hb := H.Ax.trans H.xq
  have hs := H.above_A hb
  constructor
  · change 1 ≤ (B.tail B.ξ).U (B.atCoord B.ξ B.v)
    rw [H.tail_U p]
    exact (H.high_of_cross (H.cross_i.trans H.iv)).le
  · rw [← H.coord_one p, H.tail_U p, H.coord_one p]
    exact (H.high_of_cross (H.cross_i.trans H.ix)).le
  · change 0 < (B.tail B.ξ).U (B.atCoord B.ξ B.q)
    rw [H.tail_U p]
    exact H.Upos hs
  · change (B.tail B.ξ).U (B.atCoord B.ξ B.q) ≤ _
    rw [H.tail_U p]
    exact (H.U_shift hs).le.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right H.M₁_physical (H.tail_valid p).qp.le))
  · rw [← H.tail_angle hb, ← H.tail_angle (H.Ax.trans H.xp')] at hp
    exact hp
  · rw [← H.tail_angle hb, ← H.tail_angle ha] at hy
    exact hy

theorem angular (he : B.π ≤ B.s) : (B.tail B.ξ).Angular :=
  H.angular_of_pairs (H.φ_mono he (H.ny.trans H.yp').le (H.pN.trans (H.Nd.trans H.dq)).le)
    (H.φ_mono he H.ny.le (H.yj.trans (H.jp.trans (H.pN.trans (H.Nd.trans H.dq)))).le)

end Valid

end
end SPR.N8.Data33
