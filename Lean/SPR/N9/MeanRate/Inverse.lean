import SPR.N9.RootMean.Pair

/-!
# A reciprocal estimate on a translated group of four roots

The same geometric mean occurs in the weak-root charge. The bounds
use just two applications of the two-point arithmetic-geometric mean.
-/
namespace SPR.N9.RootMean
noncomputable section

theorem pair_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < pair x y :=
  Real.sqrt_pos.mpr (mul_pos hx hy)

theorem inverses {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 / pair x y ≤ 1 / x + 1 / y := by
  have hp := pair_pos hx hy
  rw [div_add_div _ _ hx.ne' hy.ne',← pair_sq hx.le hy.le,
    div_le_div_iff₀ hp (pow_pos hp _)]
  linarith only [mul_le_mul_of_nonneg_right (pair_bound hx.le hy.le) hp.le]

theorem sum_four {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    4 / four a b c d ≤ 1 / a + 1 / b + 1 / c + 1 / d := by
  have hv := inverses (pair_pos ha hb) (pair_pos hc hd)
  unfold four
  have hab := inverses ha hb
  have hcd := inverses hc hd
  simp only [div_eq_mul_inv] at hv hab hcd ⊢
  linarith only [hab,hcd,hv]

theorem sum_shift {a b c d r t : ℝ} (hr : r ≤ t)
    (ha : t < a) (hb : t < b) (hc : t < c) (hd : t < d) :
    4 / (four (a - r) (b - r) (c - r) (d - r) - (t - r)) ≤
      1 / (a - t) + 1 / (b - t) + 1 / (c - t) + 1 / (d - t) := by
  have hp := pair_pos (pair_pos (sub_pos.mpr ha) (sub_pos.mpr hb))
    (pair_pos (sub_pos.mpr hc) (sub_pos.mpr hd))
  have he := translate hr ha.le hb.le hc.le hd.le
  exact (div_le_div_of_nonneg_left (by norm_num) hp (le_sub_iff_add_le.mpr he)).trans
    (sum_four (sub_pos.mpr ha) (sub_pos.mpr hb) (sub_pos.mpr hc) (sub_pos.mpr hd))

end
end SPR.N9.RootMean
