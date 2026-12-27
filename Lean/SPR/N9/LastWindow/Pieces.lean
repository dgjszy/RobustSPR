import SPR.N9.ArcPair.Window

/-!
# Separating the two possible locations of the earlier contact

For the small location use the strict product inequality. For
the large location use the cost paid at the intermediate point.
-/
namespace SPR.N9.LastWindow
noncomputable section
variable {D H M x y G Z : ℝ}

theorem small (f : ArcPair.Readings Z H G x y) (hm : 0 < M) (hg : M < G)
    (h : 25 * x ≤ 27 * M) : 9 * H < 4 * y := by
  have ha := f.first_pos
  have hx := f.left
  have hy := hx.trans f.step
  have hf : H * (2 * y + H) * 25 < 27 * y ^ 2 := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [f.strict, mul_le_mul_of_nonneg_right h (sq_nonneg y),
      mul_pos (mul_pos ha (sub_pos.mpr hg)) (add_pos (show 0 < 2 * y by positivity) ha),
      mul_pos (mul_pos ha f.second_pos) f.second_pos,
      mul_pos hx (mul_pos ha f.second_pos)]
  by_contra! he
  linarith only [hf, mul_nonneg (sub_nonneg.mpr he)
    (show 0 ≤ 108 * y + 43 * H by positivity), sq_pos_of_pos ha]

theorem big (hm : 0 < M) (hd : 500 * M ≤ D) (hx : 0 < x)
    (h : D < x + 54 * M) (he : x * D ^ 2 < 48 * M * (x + D) ^ 2) :
    16 * D ^ 2 < 3468 * M * x := by
  have hf : 8 * (x + D) ≤ 17 * x := by linarith only [hd, h, hm]
  have hu := pow_le_pow_left₀ (by linarith only [hd, hm, hx]) hf 2
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [he, mul_le_mul_of_nonneg_left hu hm.le]

theorem far (hm : 0 < M) (hd : 500 * M ≤ D) (hx : 0 < x)
    (h : D < x + 54 * M) (he : x * D ^ 2 < 48 * M * (x + D) ^ 2) :
    9 * D < 4 * x := by
  have hp : 0 < D := by linarith only [hm, hd]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [big hm hd hx h he, mul_le_mul_of_nonneg_right hd hx.le, mul_pos hx hp]

end
end SPR.N9.LastWindow
