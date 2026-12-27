import SPR.N9.ArcPair.Window

/-!
# A necessary inequality with neither terminal contact left in it
-/
namespace SPR.N9.ArcPair
noncomputable section

variable {Z H G x y U a E : ℝ}

private theorem adjust (hy : 0 < y) (hu : y ≤ U) (hh : 0 < H) (hg : 0 < G)
    (ha : 0 < a) (hw : U ^ 2 ≤ a * ((U + H) * (U + G))) :
    y ^ 2 ≤ a * ((y + H) * (y + G)) := by
  have hp := hy.trans_le hu
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg y),
    mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ a * (y * U * (H + G) + (y + U) * H * G) by positivity)]

private theorem penalty (hy : 0 < y) (hu : y < U) (hz : U < Z)
    (ha : 0 < a) (hl : a ≤ 1)
    (he : a * Z ^ 2 ≤ 4 * (Z - U) * (E - (1 - a) * U)) :
    0 < E ∧ a * Z ^ 2 ≤ 4 * (Z - y) * (E - (1 - a) * y) := by
  have hU := hy.trans hu
  have hZ := hU.trans hz
  have ht := sub_nonneg.mpr hl
  have hp := sub_pos.mpr hz
  have hb := pos_of_mul_pos_right ((mul_pos ha (sq_pos_of_pos hZ)).trans_le he)
    (mul_nonneg (by norm_num) hp.le)
  refine ⟨(mul_nonneg ht hU.le).trans_lt (sub_pos.mp hb),he.trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_left hu.le Z) (by norm_num))
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hu.le ht) _) hb.le (by
      exact mul_nonneg (by norm_num) (sub_pos.mpr (hu.trans hz)).le)

theorem Readings.ceiling (R : Readings Z H G x y) (hu : x + y < U) (hz : U < Z)
    (ha : 0 < a) (hl : a ≤ 1) (hw : U ^ 2 ≤ a * ((U + H) * (U + G)))
    (he : a * Z ^ 2 ≤ 4 * (Z - U) * (E - (1 - a) * U)) :
    4 * Z * H * G < U ^ 2 * E := by
  have hx := R.left
  have hy := hx.trans R.step
  have hyu : y < U := (lt_add_of_pos_left y hx).trans hu
  have hp := mul_pos hx hy
  have hr := R.weighted ha (adjust hy hyu.le R.first_pos R.second_pos ha hw)
  obtain ⟨hp',he'⟩ := penalty hy hyu hz ha hl he
  have hb : Z * H * G ≤ x * y * E := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr R.end_lt)
    linarith only [hr, mul_le_mul_of_nonneg_left he' hp.le]
  have hh : 4 * x * y < U ^ 2 := by
    linarith only [sq_nonneg (x - y), pow_lt_pow_left₀ hu (add_pos hx hy).le
      (show (2 : ℕ) ≠ 0 by decide)]
  linarith only [hb, mul_lt_mul_of_pos_right hh hp']

end
end SPR.N9.ArcPair
