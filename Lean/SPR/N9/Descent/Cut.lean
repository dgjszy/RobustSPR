import SPR.N9.Descent.Cap

/-!
# One cancellation rule for the two interior prices
-/

namespace SPR.N9.Descent

noncomputable section

open Split Pencil

/-- The same positive high factor occurs on each side. A and B are
distances between a marked position and two strictly ordered roots. -/
theorem cut {q t A B C D L M p e m : ℝ}
    (hq : 0 < q) (ht : 0 < t) (hu : t < 1) (hb : 0 < B)
    (ha : B < A) (hp : 0 < p) (hc : 0 < C) (hd : 0 < D)
    (_he : 0 < e) (hm : 0 < m) (h : 1 - t ≤ m * e)
    (hh : q * (t * (1 - t) * A * e / (p * B * C)) * D ≤ L * M) :
    q * t * (1 - t) ^ 2 * D < L * M * p * C * m := by
  rw [← mul_div_assoc,div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos (mul_pos hp hb) hc)] at hh
  have hv : B * (1 - t) < A * (m * e) :=
    (mul_lt_mul_of_pos_right ha (sub_pos.mpr hu)).trans_le
      (mul_le_mul_of_nonneg_left h (hb.trans ha).le)
  have hw := mul_lt_mul_of_pos_left hv (mul_pos (mul_pos (mul_pos hq ht)
    (sub_pos.mpr hu)) hd)
  apply lt_of_mul_lt_mul_left _ hb.le
  linarith only [hw,mul_le_mul_of_nonneg_right hh hm.le]

end
end SPR.N9.Descent

