import SPR.N9.ArcPair.Payment

/-!
# A terminal gap independent of the last quartic root

Eliminate Z between the sign of the tangent defect and the price of
that defect. The same cubic factors after replacing the two middle
distances by their geometric mean.
-/
namespace SPR.N9.ArcPair
noncomputable section
variable {x y Z H G : ℝ}

private theorem arc_margin (hy : 0 < y) (hz : y < Z) (hh : 0 < H) (hg : 0 < G) :
    (2 * y + H + G) * (Z - y) < 4 * arc Z H G y := by
  unfold arc
  field_simp
  linarith only [mul_pos (sub_pos.mpr hz)
    (show 0 < 2 * y ^ 2 + 3 * H * y + 3 * G * y + 4 * H * G by positivity)]

private theorem positive_defect (hx : 0 < x) (h : x < y) (hz : y < Z)
    (hh : 0 < H) (hg : 0 < G) (b : Bend Z H G x y) (he : x * y ^ 2 < Z * H * G) :
    H * G * (2 * y + H + G) < x * (y ^ 2 - H * G) := by
  obtain ⟨hp,hu⟩ := sharp_bill hx h b he
  have hy := hx.trans h
  have hw := hy.trans hz
  have hk : slope Z H G y < Z - y := by
    unfold slope
    linarith only [hh,hg,hy,div_pos (mul_pos (mul_pos hw hh) hg) (sq_pos_of_pos hy)]
  have ht : (2 * y + H + G) * slope Z H G y < 4 * arc Z H G y :=
    (mul_lt_mul_of_pos_left hk (by positivity)).trans (arc_margin hy hz hh hg)
  have hn := (mul_lt_mul_of_pos_right ht (sub_pos.mpr he)).trans hu
  have hl : (2 * y + H + G) * (Z * H * G - x * y ^ 2) < x * y ^ 2 * slope Z H G y := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [hn]
  apply lt_of_mul_lt_mul_left _ hw.le
  unfold slope at hl
  field_simp at hl
  linarith only [hl]

/-- The actual two distances H and G need not be in any prescribed order. -/
theorem strict_product (hx : 0 < x) (h : x < y) (hz : y < Z)
    (hh : 0 < H) (hg : 0 < G) (b : Bend Z H G x y) (hs : arc Z H G x < arc Z H G y) :
    H * G * (2 * y + H + G) < x * (y ^ 2 - H * G) := by
  rcases lt_or_ge (x * y ^ 2) (Z * H * G) with he|he
  · exact positive_defect hx h hz hh hg b he
  have hy := hx.trans h
  have hp := mul_pos hh hg
  have ht := twice hx h hz hh hg b hs
  have h₁ := mul_pos (sub_pos.mpr hs) (mul_pos hx hy)
  rw [first hx hy] at h₁
  have h₂ := pos_of_mul_pos_right h₁ (sub_pos.mpr h).le
  have h₃ : 0 < x * y - H * G := by linarith only [hp,ht]
  apply lt_of_mul_lt_mul_left _ (mul_pos hx hy).le
  linarith only [mul_pos hp h₂,mul_nonneg h₃.le (sub_nonneg.mpr he)]

theorem strict_mean {r : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 < H) (hg : 0 < G)
    (hr : 0 < r) (hr' : r ^ 2 ≤ H * G)
    (hp : H * G * (2 * y + H + G) < x * (y ^ 2 - H * G)) :
    2 * r ^ 2 < x * (y - r) := by
  have hm : 2 * r ≤ H + G := by
    by_contra! hn
    linarith only [sq_nonneg (H - G),hr',
      pow_lt_pow_left₀ hn (add_pos hh hg).le (show (2 : ℕ) ≠ 0 by decide)]
  apply lt_of_mul_lt_mul_right _ (add_pos hy hr).le
  linarith only [hp,mul_le_mul_of_nonneg_left hm (sq_nonneg r),
    mul_le_mul_of_nonneg_right hr' (show 0 ≤ 2 * y + H + G + x by positivity)]

end
end SPR.N9.ArcPair
