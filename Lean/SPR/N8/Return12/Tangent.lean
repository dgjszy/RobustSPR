import SPR.N8.Return12.First

/-!
# The tangent at unit relative span
-/

namespace SPR.N8.Return12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

theorem second_gain :
    1 + R.ξ / (R.n - R.ξ) + R.ξ * R.z * (R.z - R.ξ) / (R.r * (R.n - R.ξ) ^ 2) < R.P := by
  have he := H.h_min
  have hx := sub_pos.mpr H.ξn
  have hn := H.np
  have hr := H.rp
  have hh := H.hp
  have h₁ : R.ξ / R.h < R.ξ * (R.z + (R.n - R.ξ)) / (R.n * (R.n - R.ξ)) := by
    rw [div_lt_div_iff₀ hh (mul_pos hn hx)]
    linarith only [mul_lt_mul_of_pos_left he H.ξp]
  have hp : 0 < 1 - R.ξ / R.h := sub_pos.mpr ((div_lt_one hh).mpr (H.ξ1.trans H.h1))
  apply lt_of_lt_of_le _ H.basic.le
  apply lt_of_eq_of_lt _ ((mul_lt_mul_of_pos_left (sub_lt_sub_left h₁ 1) H.cp).trans
    (mul_lt_mul_of_pos_right H.τ₂ hp))
  unfold cost
  field_simp
  unfold Frame.z Frame.r
  ring

theorem normalized_gain :
    1 + R.e / (R.b * (1 + R.Z)) +
      R.e * R.Z * (R.b * R.Z - R.e) / (R.b ^ 2 * (1 + R.Z) ^ 2) < R.P := by
  apply lt_of_eq_of_lt _ H.second_gain
  rw [← H.zxi, ← H.Z_r]
  have hp := H.ip
  have hb := H.bp
  have hz := H.Zp
  have hr := H.rp
  field_simp
  rw [← H.b_i, ← H.e_i]
  ring

theorem stronger (h : R.P ≤ 1 + R.e * R.Z / 2) :
    2 * (1 + 2 * R.Z + 2 * R.Z ^ 2) ≤ R.b * R.Z * (1 + R.Z) * (3 + R.Z) := by
  have hp := H.Zp
  have he := H.ep
  have hb := H.bp
  have hu := H.broad
  have ht := H.normalized_gain.trans_le h
  have hh : R.e / (R.b * (1 + R.Z)) + R.e * R.Z * (R.b * R.Z - R.e) / (R.b ^ 2 * (1 + R.Z) ^ 2) <
      R.e * R.Z / 2 := by linarith only [ht]
  field_simp at hu hh
  have h₀ : 1 ≤ R.b := (le_add_of_nonneg_right
    (div_pos he (add_pos one_pos hp)).le).trans H.broad
  apply le_of_mul_le_mul_left _ hb
  linarith only [hh, mul_le_mul_of_nonneg_left hu (mul_pos hb hp).le,
    mul_nonneg (mul_pos he hp).le (sub_nonneg.mpr h₀)]

theorem limits (h : R.P ≤ 1 + R.e * R.Z / 2) : RateTables12.Limits R.Z R.e R.b := by
  refine ⟨H.Zp, H.ep, H.e1, H.first_bound h, ?_, H.broad⟩
  have hz := H.Zp
  apply le_of_mul_le_mul_right _ (show 0 < R.Z * (1 + R.Z) * (3 + R.Z) by positivity)
  linarith only [H.stronger h, mul_nonneg (sq_nonneg (R.Z - 1))
    (by positivity : 0 ≤ 11 * R.Z ^ 2 + 35 * R.Z + 32)]

end Valid

end
end SPR.N8.Return12
