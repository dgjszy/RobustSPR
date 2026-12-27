import SPR.N8.Horizontal.Left

/-!
# A uniform left test keeping the sum of the early roots
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Scale

variable (F : Scale)

theorem net {l : ℝ} (hl : 0 ≤ l) (ht : l < 1) :
    (1 + (1 - F.loss) * (F.x * l)) * (1 - l) * (1 - F.a) * (F.k + l) * (F.k + F.r) * (1 +
      F.x * l) ^ 3 <
      ((1 - F.a * l) * (1 - F.η * l)) ^ 2 * (F.k + F.h * l) ^ 2 * (1 + F.x) ^ 3 := by
  have h₁ : 1-F.loss ≤ F.I+F.P := by
    linarith only [F.ai,F.bp',show 1-(F.A+F.B) ≤ F.loss from le_max_right _ _]
  have h_0 := F.xp
  have h_1 := F.IP
  have h_2 := F.PP
  have h_3 := F.kp
  have h_4 := F.rp
  have h_5 := F.LP
  have h_6 := F.RP
  have h₂ : 1+(1-F.loss)*(F.x*l) ≤ (1+F.I*(F.x*l))*(1+F.P*F.x) := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg F.xp.le hl),
      mul_le_of_le_one_right (mul_pos F.PP F.xp).le ht.le,
      mul_nonneg (mul_nonneg F.IP.le (mul_nonneg F.xp.le hl)) (mul_pos F.PP F.xp).le]
  have ht₁ := sub_pos.mpr ht
  have ht₂ := sub_pos.mpr F.at'
  have hf := sub_nonneg.mpr F.loss_one
  have he : 1+F.x*l ≤ 1+F.L*(F.x*l) :=
    add_le_add_right (le_mul_of_one_le_left (by positivity) F.ltL.le) _
  have hg : 1+F.x ≤ 1+F.R*F.x :=
    add_le_add_right (le_mul_of_one_le_left F.xp.le F.ltR.le) _
  have hd := mul_le_mul (mul_le_mul h₂ he (by positivity) (by positivity)) hg
    (by positivity) (by positivity)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1+F.x by positivity)
  have hq := F.left_bound hl ht
  have hv := mul_le_mul_of_nonneg_right hd
    (show 0 ≤ (1-l)*(1-F.a)*(F.k+l)*(F.k+F.r)*(1+F.x*l)^2 by positivity)
  simp only [mul_assoc] at hv hq
  convert hv.trans_lt hq using 1 <;>
    simp only [pow_succ,mul_assoc,mul_comm,mul_left_comm]

end Scale

end
end SPR.N8.Horizontal
