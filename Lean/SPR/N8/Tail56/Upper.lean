import SPR.N8.Tail56.Barrier

/-!
# Excluding the high odd-width slope when the affine root lies far to the left
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

theorem upper {n z w b : ℝ} (hz : 0 < z) (h₁ : z < 1) (hw : 0 < w)
    (h₂ : w < z) (hb : z < b) (hd : b * (b - 1) < 5 * w) (hn : n ≤ 3)
    (he : min (2 * b / (b - z)) n < (2 - z) / (1 - z) - w / (z - w)) :
    w / (z - w) - z / (1 - z) < 2 - n := by
  have ht : (2-z)/(1-z) = 2+z/(1-z) := by
    have := sub_pos.mpr h₁
    field_simp
    ring
  rcases le_or_gt n (2*b/(b-z)) with h|h
  · rw [min_eq_right h] at he
    linarith only [he,ht]
  rw [min_eq_left h.le] at he
  have ha := sub_pos.mpr h₁
  have hc := sub_pos.mpr h₂
  have hg := sub_pos.mpr hb
  rw [div_lt_iff₀ hg] at h
  have hk : 3*z < b := by linarith only [h,mul_le_mul_of_nonneg_right hn hg.le]
  have hi : b-3*z+2*z^2 > 0 := by nlinarith
  field_simp at he
  have hj : 2-z < b := by
    apply lt_of_mul_lt_mul_left _ (sq_pos_of_pos hz).le
    linarith only [he,mul_pos hw hi]
  exfalso
  linarith only [barrier hj hk,mul_lt_mul_of_pos_right hd hi,he]

end
end SPR.N8.Tail56
