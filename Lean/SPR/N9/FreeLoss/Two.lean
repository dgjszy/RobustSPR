import SPR.N9.FreeLoss.Caps

/-!
# Simultaneous bounds on the unmodified chord and the actual seventh row
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem eighth_loss :
    C.chord.d * C.chord.S <
      C.capped C.p - (1 - C.capped C.p * C.relativeSpan) * C.angleRise := by
  apply C.slope_bound _ (C.head_cap C.vp C.pq)
  exact sub_nonneg.mpr ((mul_le_of_le_one_left C.relativeSpan_pos.le
    (C.capped_le _)).trans C.relativeSpan_lt.le)

theorem seventh_dist : C.relDist C.y < 1 - C.chord.T := by
  have := sub_pos.mpr C.vq
  change C.relDist C.y < 1 - C.backPt C.q
  unfold relDist backPt lateUnit
  field_simp
  linarith only [C.ny]

theorem seventh_loss :
    C.yAmplitude * ((1 / (1 - C.chord.T) - C.capped C.y) * (1 + C.angleRise * C.relativeSpan)) <
      C.yFee := by
  refine C.yFee_floor ?_ ?_
  · exact sub_nonneg.mpr ((mul_le_of_le_one_left (sub_pos.mpr C.chord.to_one).le
      (C.capped_le _)).trans (sub_le_self _ C.chord.tp.le))
  · have h := mul_lt_mul_of_pos_left C.seventh_dist (C.capped_pos C.vy.le)
    exact (mul_lt_mul_of_pos_right (sub_lt_sub_left h _) (C.leadingPart_pos C.vq.le)).trans
      (C.head_cap C.vy (C.yp.trans C.pq))

theorem eighth_square {u : ℝ} (hp : 0 ≤ u) (hu : u ^ 2 * C.chord.S ≤ C.chord.T) :
    C.shapeLoss C.p ≤ C.increment / ((C.q - C.v) * (1 + u) ^ 4) := by
  apply C.shapeLoss_square C.vp.le hp
  change u ^ 2 * C.backPt C.p ≤ C.backPt C.q at hu
  rw [backPt,backPt,← mul_div_assoc,div_le_div_iff₀
    (sub_pos.mpr C.vp) (sub_pos.mpr C.vq)] at hu
  apply le_of_mul_le_mul_left _ C.lateUnit_pos
  linarith only [hu]

theorem seventh_square {u : ℝ} (hp : 0 ≤ u) (hu : u ^ 2 ≤ C.chord.T) :
    C.shapeLoss C.y ≤ C.increment / ((C.q - C.v) * (1 + u) ^ 4) := by
  apply C.shapeLoss_square C.vy.le hp
  exact ((le_div_iff₀ (sub_pos.mpr C.vq)).mp hu).trans (sub_le_sub_right C.ny.le C.v)


end SPR.N9.FreePin.Layout
end
