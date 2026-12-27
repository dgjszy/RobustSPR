import SPR.N9.FreeChord.Budget

/-!
# Two elementary divided differences to the right of the true third odd root
-/

noncomputable section
namespace SPR.N9.FreeSeventh

/-- No derivative is needed, and the two factors h and γ need not be ordered. -/
theorem growth {b k h n y : ℝ} (hb : b < k) (hh : k < h) (hn : h < n) (hy : n < y) :
    (n - h) * (n - b) / (n - k) + (y - n) < (y - h) * (y - b) / (y - k) := by
  have := sub_pos.mpr (hh.trans hn)
  have := sub_pos.mpr ((hh.trans hn).trans hy)
  field_simp
  linarith only [mul_pos (mul_pos (sub_pos.mpr hb) (sub_pos.mpr hh)) (sub_pos.mpr hy)]

theorem terminal_ratio {n y p N δ : ℝ} (hn : n < y) (hy : y < p)
    (hp : p < N) (hd : N < δ) :
    (N - n) * (p - y) < (δ - y) * (p - n) := by
  linarith only [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hn),
    mul_pos (sub_pos.mpr hd) (sub_pos.mpr (hn.trans hy))]



end SPR.N9.FreeSeventh
end
