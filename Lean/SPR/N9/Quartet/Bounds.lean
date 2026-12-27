import SPR.N9.Quartet.Monomial

/-!
# Reading the two elementary parameterizations at the actual roots
-/

namespace SPR.N9.Quartet

noncomputable section


theorem by_small {m h k : ℝ} (hm : 0 < m) (hh : 0 < h) (hl : h < m)
    (hb : 0 < m + k) (ht : (m - h) * ((m + 1) * (1 + 2 * (m + k))) < h * m * (m + k))
    (i : ℕ) (hi : i ≤ 4) : pays i m h k := by
  let s := h * m * (m + k) / ((m - h) * ((m + 1) * (1 + 2 * (m + k)))) - 1
  have hd := sub_pos.mpr hl
  have hs : 0 ≤ s := sub_nonneg.mpr ((one_lt_div (by positivity)).mpr ht).le
  have he : smallRoot m (m + k) s = h := by
    unfold smallRoot s
    rw [add_sub_cancel]
    field_simp
    ring
  simpa only [he,add_sub_cancel_left] using close_root hm hb hs i hi

theorem by_large {m h k : ℝ} (hm : 2 ≤ m) (hh : 4 * (m - h) < h)
    (hl : h < m) (hk : -2 ≤ k) (i : ℕ) (hi : i ≤ 4) : pays i m h k := by
  let s := h / (m - h) - 4
  have hd := sub_pos.mpr hl
  have hs : 0 ≤ s := sub_nonneg.mpr ((lt_div_iff₀ hd).mpr hh).le
  have hh₀ : 0 < h := by linarith only [hh,hl]
  have he : largeRoot m s = h := by
    unfold largeRoot s
    rw [add_sub_cancel]
    have hm₀ : 0 < m := hh₀.trans hl
    rw [show 5 + (h / (m - h) - 4) = m / (m - h) by field_simp; ring]
    field_simp
  have hy : 0 ≤ k + 2 := by linarith only [hk]
  simpa only [sub_add_cancel,add_sub_cancel_right,he] using far_root (sub_nonneg.mpr hm) hy hs i hi

end
end SPR.N9.Quartet

