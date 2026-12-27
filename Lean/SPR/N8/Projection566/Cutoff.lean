import SPR.N8.Projection566.Reciprocal

/-!
# Recovering the middle reciprocal and the slope bound from the gap
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

theorem at_D : (1 - P.g * P.D) * (1 - P.N) = P.w * (P.D - P.N) := by
  have hd := sub_pos.mpr (P.NX.trans P.XD)
  unfold w gap
  field_simp

theorem D_one : P.D < 1 := P.DV.trans P.V1

theorem w_bound : 1 - P.g * P.D < P.w := by
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr (P.NX.trans P.XD).le)
  rw [← P.at_D]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right P.D_one _) (sub_pos.mpr P.gD)

/-- The rational upper bound for D, cross multiplied. -/
theorem ceiling_D {g w n : ℝ} (hg : g ≤ P.g) (hw : w ≤ P.w) (hw₀ : 0 ≤ w)
    (hn : P.N ≤ n) (hn₁ : n ≤ 1) :
    P.D * (g * (1 - n) + w) ≤ 1 - n + n * w := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hg)
    (mul_nonneg P.Dp.le (sub_nonneg.mpr hn₁))
  rcases le_total n P.D with h | h
  · linarith only [P.at_D, h₁,
      mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr P.w_bound.le),
      mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr h)]
  · linarith only [h₁, mul_nonneg (sub_nonneg.mpr P.gD.le) (sub_nonneg.mpr hn₁),
      mul_nonneg hw₀ (sub_nonneg.mpr h)]

theorem rate_upper :
    P.σ ≤ 1 / (1 + (1 - P.e / P.g) * ((1 + P.u) * P.gap + P.a / (1 - P.a))) := by
  have hh := P.cap
  have hp := P.σp
  have ha := P.ap
  have he := sub_pos.mpr (P.e1.trans P.g1)
  have hg := P.gp
  have hu := P.up
  have hw := sub_pos.mpr P.a1
  have hx := P.gap_pos
  have ht := sub_pos.mpr ((div_lt_one hg).mpr (P.e1.trans P.g1))
  rw [le_div_iff₀ (by positivity)]
  unfold β at hh
  field_simp at hh ⊢
  linarith only [hh]

end Profile

end
end SPR.N8.Projection566
