import SPR.N8.Head12.Two

/-!
# The conversion factor retains the far - root separation
-/

namespace SPR.N8.Head12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem distance : 0 < R.n * (R.k - 2 * R.e) + R.e ^ 2 := by
  have h : 0 < R.k - 2 * R.e := by linarith only [H.ek, H.e1]
  exact add_pos_of_pos_of_nonneg (mul_pos H.np h) (sq_nonneg _)

theorem distance_h : (R.n - R.e) ^ 2 * R.h < R.n ^ 2 * (R.h - R.e) := by
  have h : 0 < R.n - R.k + (R.n - R.e) := add_pos (sub_pos.mpr H.kn) (sub_pos.mpr H.en)
  have ha : R.n ^ 2 < (2 * R.n - R.e) * R.h := by
    apply lt_of_mul_lt_mul_right _ h.le
    have hb : 0 < 2 * R.n - R.e := by linarith only [H.en, H.np]
    linarith only [mul_lt_mul_of_pos_left H.span hb, mul_pos H.np H.distance]
  linarith only [mul_lt_mul_of_pos_left ha H.ep]

theorem distance_d :
    (R.n - R.e) ^ 3 < (R.n - R.k + (R.n - R.e)) * (R.n * (R.h - R.e)) := by
  linarith only [mul_lt_mul_of_pos_left H.span H.np, mul_pos H.ep H.distance]

theorem distance_total :
    (R.n - R.e) ^ 2 * (R.h + R.d) <
      (1 + R.d * (R.n - R.k) / ((R.n - R.e) * (R.n + R.d))) *
        (R.n * (R.n + R.d) * (R.h - R.e)) := by
  have h := sub_pos.mpr H.en
  have hn := H.nd
  field_simp
  linarith only [mul_lt_mul_of_pos_left H.distance_h h, mul_lt_mul_of_pos_left H.distance_d H.dp]

theorem distance_ratio : (R.n - R.k) / ((R.n - R.e) * (R.n + R.d)) < 1 / (4 + R.d) := by
  have hd := H.dp
  rw [div_lt_div_iff₀ (mul_pos (sub_pos.mpr H.en) H.nd) (by positivity)]
  linarith only [sq_nonneg (R.n - R.e - 2), mul_pos (sub_pos.mpr H.en) H.ep,
    H.ek, mul_pos H.dp (sub_pos.mpr H.ek')]

theorem conversion :
    (R.n - R.e) ^ 2 * (R.h + R.d) < R.M * (R.n * (R.n + R.d) * (R.h - R.e)) := by
  have h := mul_lt_mul_of_pos_left H.distance_ratio H.dp
  rw [← mul_div_assoc, ← mul_div_assoc, mul_one] at h
  exact H.distance_total.trans (mul_lt_mul_of_pos_right (add_lt_add_right h 1)
    (mul_pos (mul_pos H.np H.nd) (sub_pos.mpr H.eh)))

end Valid

end
end SPR.N8.Head12
