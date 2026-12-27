import SPR.N9.LateMirror.Distances

/-!
# Comparing the upper contact with the final low-odd contact

First cancel the two actual leading amplitudes. Then compare against
the old terminal price, before dropping either middle gap.
-/
namespace SPR.N9.LateMirror
noncomputable section

theorem balance {h γ n m j p δ q l A B : ℝ}
    (hh : 0 < h) (hg : h < γ) (hn : γ < n) (hm : n < m)
    (hj : m < j) (hp : j < p) (hd : p < δ) (hq : δ < q) (hl : q < l)
    (ht : n * A < m * B)
    (he : A * (j - m) * (m - n) = (l - m) * (m - h) * (m - γ) * (δ - m))
    (hf : B * (q - j) < (l - q) * (q - h) * (q - γ)) :
    (γ - h) * (p - m) * (q - j) < (j - m) * (q - h) * (q - γ) := by
  have hm₀ := hh.trans (hg.trans (hn.trans hm))
  have hv := hj.trans (hp.trans (hd.trans hq))
  have h₁ : m * (γ - h) < n * (m - h) := by
    linarith only [mul_pos hm₀ (sub_pos.mpr hn), mul_pos hh (sub_pos.mpr hm)]
  have h₂ : m * (γ - h) * (m - n) * (p - m) * (l - q) <
      n * (m - h) * (m - γ) * (δ - m) * (l - m) := by
    have h₀ := mul_pos hm₀ (sub_pos.mpr hg)
    have ha := sub_pos.mpr hm
    have hb := sub_pos.mpr (hj.trans hp)
    have hc := sub_pos.mpr hl
    gcongr
  have hs := sub_pos.mpr (hp.trans (hd.trans hq))
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos hm₀ (sub_pos.mpr hm)) (sub_pos.mpr hl)).le
  linarith only [mul_lt_mul_of_pos_right h₂ hs,
    congrArg (fun u : ℝ => n * u * (q - j)) he,
    mul_lt_mul_of_pos_right ht (mul_pos (mul_pos (sub_pos.mpr hj) (sub_pos.mpr hm)) hs),
    mul_lt_mul_of_pos_left hf (mul_pos (mul_pos hm₀ (sub_pos.mpr hj)) (sub_pos.mpr hm))]

theorem limit {x y H G M : ℝ} (hx : 0 < x) (hxy : x < y) (hh : 0 < H)
    (hg : 0 < G) (hm : 0 < M) (hc : M < G)
    (he : H * G * (2 * y + H + G) < x * (y ^ 2 - H * G))
    (h : G < H → (H - G) * (x + M) * y < M * (y + H) * (y + G)) :
    6 * H < 5 * y := by
  by_contra! hu
  have hy := hx.trans hxy
  have ht := small hx hxy hh hg he hu
  have hhg : G < H := by linarith only [ht, hu, hy]
  have hb := combine hx hy hh hg hm hc hhg he (h hhg)
  have h₁ : 13 / 24 * y ≤ H - G := by linarith only [hu, ht]
  have h₂ : y + G ≤ 31 / 24 * y := by linarith only [ht]
  have h₃ : y - H ≤ y / 6 := by linarith only [hu]
  linarith only [hb, mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) h₁ 2) hy.le, mul_le_mul h₃ (pow_le_pow_left₀
      (add_pos hy hg).le h₂ 2) (sq_nonneg _) (by positivity), pow_pos hy 3]

end
end SPR.N9.LateMirror
