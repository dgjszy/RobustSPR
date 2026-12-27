import SPR.N8.High33.Cost
import SPR.N8.High33.Combined

/-!
# Combining the common coefficient and the reserve at v and 1
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

theorem actual_factor {d t : ℝ} (hd : 0 < d) (hu : 1 ≤ R.U t)
    (hh : R.α * d * ((R.q - R.A) / (R.q - R.i)) ≤ R.premium / R.β) :
    R.α * (R.q - R.A) / (R.q - R.i) ≤ R.χ t / d * R.premium := by
  have hp := one_pos.trans H.premium_gt
  have hb := H.βp
  have hh' : R.premium / R.β ≤ R.χ t * R.premium := by
    rw [χ, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hp.le hu) hb.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  convert hh.trans hh' using 1
  ring

theorem actual_v {a x : ℝ} (ha : 0 < a)
    (hx : a * (R.q - R.A) / (R.q - R.i) ≤ x * R.premium) :
    a * (R.Y - R.v) < x * ((R.v - R.i) / (R.v - R.A)) *
      (R.Y - R.v) * ((R.O - R.v) / (R.N - R.v)) := by
  have h₁ : (R.q - R.i) / (R.q - R.A) < (R.v - R.i) / (R.v - R.A) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr H.Aq) (sub_pos.mpr H.Av)]
    linarith only [mul_pos (sub_pos.mpr H.iA) (sub_pos.mpr H.vq)]
  have hi := sub_pos.mpr H.iq
  have hp := sub_pos.mpr H.Aq
  have hl := div_pos (mul_pos ha hp) hi
  have hx' := pos_of_mul_pos_left (hl.trans_le hx) (one_pos.trans H.premium_gt).le
  have hv := div_pos (sub_pos.mpr H.iv) (sub_pos.mpr H.Av)
  have h₂ : a < x * R.premium * ((R.v - R.i) / (R.v - R.A)) := by
    apply lt_of_eq_of_lt _ ((mul_lt_mul_of_pos_left h₁ hl).trans_le
      (mul_le_mul_of_nonneg_right hx hv.le))
    field_simp
  have h₃ := mul_lt_mul_of_pos_right h₂ (sub_pos.mpr H.vY)
  linarith only [h₃, mul_lt_mul_of_pos_left H.premium_v
    (mul_pos (mul_pos hx' hv) (sub_pos.mpr H.vY))]

theorem actual_x {a x : ℝ} (ha : 0 < a)
    (hx : a * (R.q - R.A) / (R.q - R.i) ≤ x * R.premium) :
    a * ((1 - R.A) * R.b 1 * (R.C / R.z)) <
      x * R.b 1 * R.H * ((R.Y - 1) / (R.k - 1)) * ((R.O - 1) / R.z) := by
  have hp := one_pos.trans H.premium_gt
  have hz := H.zp
  have he := H.scaled_x ha hx
  have hg := mul_pos (mul_pos ha (sub_pos.mpr H.A1)) (H.bpos one_pos)
  have h₁ := div_lt_div_of_pos_right H.premium_x hz
  rw [mul_div_assoc] at h₁
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [he, mul_lt_mul_of_pos_left h₁ hg]

end Valid

end
end SPR.N8.Tail33
