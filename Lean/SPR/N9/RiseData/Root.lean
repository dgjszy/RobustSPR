import SPR.N9.RiseData.Early

/-!
# Two consequences of retaining the low odd ratio

The root bound uses both price inequalities before eliminating η.
The origin price uses the same moving factor at b.
-/

noncomputable section
namespace SPR.N9.RiseData
open Pencil Pencil.Middle Split Chord9.Free FifthGain PeakPrice

variable (M : Face)

theorem root (ht : lifted M) :
    P M / z M * (1 + delta M) < budget M * (R M / z M + delta M) := by
  have h₁ : fraction M < η M / z M + delta M := by
    rw [delta,← add_div,show η M + (e M - η M) = e M by ring]
    exact fraction_lt M ht
  have h₂ := div_lt_div_of_pos_right (root_price M ht) (zp M)
  have h₃ := mul_lt_mul_of_pos_left h₁
    (mul_pos (div_pos (P_pos M) (zp M)) (add_pos one_pos (dp M)))
  have h₄ := mul_lt_mul_of_pos_right (cost M ht) (dp M)
  rw [mul_div_assoc,mul_div_assoc] at h₂
  apply lt_of_mul_lt_mul_left _ (fp M).le
  linarith only [h₂,h₃,h₄]

theorem price_initial (ht : lifted M) :
    1 + delta M < fraction M * budget M * V M (b M) := by
  apply lt_of_mul_lt_mul_left _ (R_pos M).le
  linarith only [price_b M ht,
    mul_lt_mul_of_pos_right (Rη M) (add_pos one_pos (dp M))]

theorem b_dom :
    b M / K M < (P M / z M - delta M) * (z M / I M) := by
  have hz := zp M
  have hi := ip M
  have hk : 0 < K M := (E M).kp
  have hh : b M < P M - (e M - η M) := by
    linarith only [bR M,Rη M,eP M]
  rw [delta]
  field_simp
  linarith only [mul_lt_mul_of_pos_right hh hk,
    mul_lt_mul_of_pos_left (IK M) (b_pos M)]

theorem early_bound (ht : lifted M) :
    (1 + delta M) * (1 - (P M / z M - delta M) * (z M / I M)) ≤
      V M 0 * (fraction M * budget M) := by
  have hk : 0 < K M := (E M).kp
  have hb := (bz M).trans (E M).ik
  have hh : V M (b M) * (1 - b M / K M) < V M 0 := by
    field_simp
    linarith only [tilt M (b_pos M) hb]
  have hv := sub_pos.mpr ((div_lt_one hk).mpr hb)
  linarith only [mul_lt_mul_of_pos_left (b_dom M) (add_pos one_pos (dp M)),
    mul_lt_mul_of_pos_right (price_initial M ht) hv,
    mul_lt_mul_of_pos_left hh (mul_pos (fp M) (budget_pos M))]

end SPR.N9.RiseData
end
