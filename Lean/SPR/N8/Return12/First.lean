import SPR.N8.Return12.Frame

/-!
# The preliminary strict lower bound for the price
-/

namespace SPR.N8.Return12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

theorem e_i : R.e * R.i = R.ξ := div_mul_cancel₀ _ H.ip.ne'
theorem b_i : R.b * R.i = R.r := div_mul_cancel₀ _ H.ip.ne'
theorem Z_r : R.Z * R.r = R.z := div_mul_cancel₀ _ H.rp.ne'
theorem zxi : R.r * (1 + R.Z) = R.n - R.ξ := by
  have h := H.Z_r
  unfold Frame.z Frame.r at *
  linarith only [h]

theorem t1 : R.τ * R.r < R.P := by
  have e : R.ξ / R.h < R.ξ :=
    (div_lt_self H.ξp H.h1)
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_left e 1) H.τp).trans H.basic

theorem first_gain : 1 + R.e / (R.b * (1 + R.Z)) < R.P := by
  have hx := sub_pos.mpr H.ξn
  have hr := H.rp
  have hi := H.ip
  have hb := H.bp
  have hz := H.Zp
  have he : R.e / (R.b * (1 + R.Z)) = R.ξ / (R.n - R.ξ) := by
    rw [div_eq_div_iff (by positivity : 0 < R.b * (1 + R.Z)).ne' hx.ne', ← H.zxi]
    rw [← H.b_i, ← H.e_i]
    ring
  rw [he]
  apply lt_of_eq_of_lt _ ((mul_lt_mul_of_pos_right H.τ₂ hr).trans H.t1)
  unfold Frame.cost
  field_simp
  ring

theorem price_gt : 1 < R.P :=
  (lt_add_of_pos_right _ (div_pos H.ep (mul_pos H.bp (add_pos one_pos H.Zp)))).trans H.first_gain

theorem first_bound (h : R.P ≤ 1 + R.e * R.Z / 2) :
    2 ≤ R.b * (R.Z * (1 + R.Z)) := by
  have hh : R.e / (R.b * (1 + R.Z)) < R.e * R.Z / 2 := by linarith only [h, H.first_gain]
  have he := H.ep
  have hb := H.bp
  have hz := H.Zp
  field_simp at hh
  linarith only [hh]

theorem K_min : (1 - R.v / R.n) * (R.n - R.ξ) / R.z < R.K := by
  have he : R.v * R.s < R.v / R.n := by
    rw [Frame.s, mul_one_div]
    exact div_lt_div_of_pos_left H.vp H.np H.nδ
  have ht := mul_lt_of_lt_one_right H.zp H.T1
  have hd : (1 - R.v / R.n) * (R.n - R.ξ) < R.D :=
    mul_lt_mul_of_pos_right (sub_lt_sub_left he _) (sub_pos.mpr H.ξn)
  exact (div_lt_div_of_pos_right hd H.zp).trans
    (div_lt_div_of_pos_left H.Dp (mul_pos H.zp H.Tp) ht)

theorem h_min : R.n * (R.n - R.ξ) < R.h * (R.z + (R.n - R.ξ)) := by
  have hx := H.K_min
  have he := (mul_lt_mul_of_pos_right hx (sub_pos.mpr H.hn)).trans H.position
  have hn := H.np
  have hz := H.zp
  field_simp at he
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr H.vn).le
  linarith only [he, mul_pos (mul_pos H.vp H.zp) (sub_pos.mpr H.hn)]

end Valid

end
end SPR.N8.Return12
