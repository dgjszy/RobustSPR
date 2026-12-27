import SPR.N9.ArcPair.Strict

/-!
# The last distance exceeds six fifths of the preceding weak gap

The same H,G,x,y occur in both estimates. There is no presumption that
the two gaps H and G are ordered.
-/
namespace SPR.N9.LateMirror
noncomputable section
variable {x y H G M : ℝ}

/-- In the short interval the two contacts give an especially small G. -/
theorem small (hx : 0 < x) (hxy : x < y) (hh : 0 < H) (hg : 0 < G)
    (he : H * G * (2 * y + H + G) < x * (y ^ 2 - H * G))
    (hu : 5 * y ≤ 6 * H) : 24 * G < 7 * y := by
  have hy := hx.trans hxy
  have hp := mul_pos hh hg
  have ht := pos_of_mul_pos_right
    ((mul_pos hp (by positivity : 0 < 2 * y + H + G)).trans he) hx.le
  have h₀ : H * G * (3 * y + H + G) < y ^ 3 := by
    linarith only [he, mul_lt_mul_of_pos_right hxy ht]
  by_contra! h
  have h₁ : 5 / 6 * y ≤ H := by linarith only [hu]
  have h₂ : 7 / 24 * y ≤ G := by linarith only [h]
  have h₃ := mul_le_mul h₁ h₂ (by positivity) hh.le
  have h₄ : 33 / 8 * y ≤ 3 * y + H + G := by linarith only [h₁, h₂]
  linarith only [h₀, mul_le_mul h₃ h₄ (by positivity) hp.le, pow_pos hy 3]

/-- Combine the two prices before estimating the gap. -/
theorem combine (hx : 0 < x) (hy : 0 < y) (hh : 0 < H) (hg : 0 < G)
    (hm : 0 < M) (hc : M < G) (hhg : G < H)
    (he : H * G * (2 * y + H + G) < x * (y ^ 2 - H * G))
    (h : (H - G) * (x + M) * y < M * (y + H) * (y + G)) :
    y * (H - G) ^ 2 < (y - H) * (y + G) ^ 2 := by
  have hu := sub_pos.mpr hhg
  have hb := pos_of_mul_pos_right ((mul_pos (mul_pos hh hg)
    (by positivity : 0 < 2 * y + H + G)).trans he) hx.le
  have ha : M * (y + H) ^ 2 < (x + M) * (y ^ 2 - H * G) := by
    linarith only [he, mul_pos (mul_pos hh (sub_pos.mpr hc))
      (by positivity : 0 < 2 * y + H + G)]
  have hj := mul_lt_mul_of_pos_right h hb
  have hk := mul_lt_mul_of_pos_left ha (mul_pos hu hy)
  have hf : (H - G) * y * (y + H) < (y + G) * (y ^ 2 - H * G) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hm (add_pos hy hh)).le
    linarith only [hj, hk]
  linarith only [hf]

end
end SPR.N9.LateMirror
