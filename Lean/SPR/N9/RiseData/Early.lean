import SPR.N9.RiseData.Range

/-!
# The second row pays for the first true odd gap

Retain the ratio of distances to η and R until the moving even price
has been bounded. This supplies a lower bound for R as well as a
lower bound on the price at zero.
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

theorem odd_term :
    (z M - b M) * (z M + (e M - η M)) <
      z M * (p M - b M + (e M - η M)) := by
  linarith only [mul_pos (zp M) (sub_pos.mpr (ig M)),
    mul_pos (b_pos M) (sub_pos.mpr (ηe M))]

theorem sharper (ht : lifted M) :
    (c M - b M) * (η M - b M) * (z M + (e M - η M)) <
      (s M - c M) * (R M - b M) * V M (b M) * (P M - b M) := by
  have hv := gain_pos M ((bz M).trans (E M).ik)
  have hb := sub_pos.mpr ((bR M).trans (E M).rs)
  have h₁ := mul_lt_mul_of_pos_left (odd_term M) (left_pos M)
  have h₂ := mul_lt_mul_of_pos_right (sharp_b M ht) (zp M)
  have h₃ := mul_lt_mul_of_pos_right (early_product M ht)
    (mul_pos (sub_pos.mpr (bR M)) (mul_pos hv hb))
  unfold leftB at h₁ h₂
  unfold rightB at h₂
  apply lt_of_mul_lt_mul_left _ (mul_pos (b_pos M) (sub_pos.mpr (bz M))).le
  linarith only [h₁,h₂,h₃]

theorem keep (ht : lifted M) :
    (c M - R M) * (η M - b M) * (z M + (e M - η M)) <
      (s M - c M) * (R M - b M) * V M (b M) * (P M - R M) := by
  have hh := mul_pos (sub_pos.mpr (bR M)) (sub_pos.mpr (cP M))
  have hd := add_pos (zp M) (sub_pos.mpr (ηe M))
  have hp := sub_pos.mpr ((bR M).trans (Rη M))
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ((bR M).trans (E M).rs)).le
  linarith only [mul_lt_mul_of_pos_right (sharper M ht) (sub_pos.mpr (E M).rs),
    mul_pos hh (mul_pos hp hd)]

theorem price_b (ht : lifted M) :
    η M * (1 + delta M) < R M * (fraction M * budget M) * V M (b M) := by
  have hc := sub_pos.mpr (cz M)
  have hz := zp M
  have hr := sub_pos.mpr (R_c M)
  have hd := add_pos (zp M) (sub_pos.mpr (ηe M))
  rw [fraction,budget,delta]
  field_simp
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (bR M)).le
  linarith only [mul_lt_mul_of_pos_left (keep M ht) (R_pos M),
    mul_pos (mul_pos hr hd) (mul_pos (b_pos M) (sub_pos.mpr (Rη M)))]

theorem root_price (ht : lifted M) :
    P M / z M * (1 + delta M) * η M < fraction M * budget M * R M := by
  have hh := mul_lt_mul_of_pos_right (price_b M ht) (P_pos M)
  have hr := mul_lt_mul_of_pos_left (early_cap M)
    (mul_pos (R_pos M) (mul_pos (fp M) (budget_pos M)))
  have hz := zp M
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ hz]
  linarith only [hh,hr]

theorem cost (ht : lifted M) :
    P M / z M * (1 + delta M) < fraction M * budget M := by
  apply lt_of_mul_lt_mul_right _ (R_pos M).le
  exact (mul_lt_mul_of_pos_left (Rη M)
    (mul_pos (div_pos (P_pos M) (zp M)) (add_pos one_pos (dp M)))).trans (root_price M ht)

end SPR.N9.RiseData
end
