import SPR.N9.Crest.Secant

/-!
# A direct square estimate when the gain reaches one
-/
namespace SPR.N9.Crest
noncomputable section

/-- One comparison gives both the half-angle and the square bound. -/
theorem large_curve {s h b : ℝ} (hs : 1 ≤ s) (hh : 1 / 2 < h) (hh' : h < 1)
    (hb : b < h) (hi : h * s ^ 2 < 1) :
    s ^ 2 / (1 - h) ≤ Projection.curve h s b 1 := by
  have hp : 0 < h := by linarith only [hh]
  have hsp : 0 < s := zero_lt_one.trans_le hs
  have hm : h * s < 1 :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hs (by decide : (2 : ℕ) ≠ 0)) hp.le).trans_lt hi
  have hx : s - 1 < s ^ 2 * h * (1 - h) := by
    linarith only [hi,sq_nonneg (s - 1),
      mul_pos (mul_pos (pow_pos hsp 2) (sub_pos.mpr hh)) (sub_pos.mpr hh')]
  have hy : s - 1 < s ^ 2 * h * (2 - h - h * s) := by
    linarith only [hx,mul_pos (mul_pos (pow_pos hsp 2) hp) (sub_pos.mpr hm)]
  have he := mul_le_mul_of_nonneg_left hy.le (sub_nonneg.mpr hs)
  have hz : (1 - s) ^ 2 / (1 - b) * (1 - h) ≤ (1 - s) ^ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr (hb.trans hh'))]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hb.le _) (sq_nonneg _)
  simp only [Projection.curve,one_pow,mul_one]
  rw [div_le_div_iff₀ (sub_pos.mpr hh') (pow_pos (sub_pos.mpr hm) 2)]
  linarith only [he,hz]

end
end SPR.N9.Crest
