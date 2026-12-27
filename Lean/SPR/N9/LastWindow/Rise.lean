import SPR.N9.LastHermite.Pair

/-!
# Converting the two Hermite alternatives into a gap

In the large-distance regime a positive derivative of the
rational cubic implies an explicit lower bound on p - j.
-/
namespace SPR.N9.LastWindow
noncomputable section
open LastHermite
variable {M x y A B C D H : ℝ}

theorem first (hm : 0 < M) (ha : 499 * M ≤ A) (hb : 499 * M ≤ B)
    (hx : 27 * M ≤ 25 * x) (hy : 500 * M ≤ y) :
    2 * (M * A * B) * (1 / (x + M) + 1 / (y + M)) <
      A * B - M * (A + B) := by
  have h₁ : 0 < A := by linarith
  have h₂ : 0 < B := by linarith
  have h₃ : 0 < x := by linarith
  have h₄ : 0 < y := by linarith
  have he : 2 * M * (1 / (x + M) + 1 / (y + M)) < 99 / 100 := by
    have hp := one_div_le_one_div_of_le (show 0 < 52 * M / 25 by positivity)
      (show 52 * M / 25 ≤ x + M by linarith only [hx])
    have hq := one_div_le_one_div_of_le (show 0 < 500 * M by positivity)
      (show 500 * M ≤ y + M by linarith only [hy, hm])
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add hp hq)
      (show 0 ≤ 2 * M by positivity))
    field_simp
    norm_num
  linarith only [mul_lt_mul_of_pos_right he (mul_pos h₁ h₂),
    mul_le_mul_of_nonneg_left ha h₂.le, mul_le_mul_of_nonneg_left hb h₁.le,
    mul_pos h₁ h₂]

theorem growth (hm : 0 < M) (hd : 0 < D) (hc : D ≤ C)
    (hx : 27 * M ≤ 25 * x)
    (he : 0 < rate ((C - M) * (D - M) - M * (C - M + (D - M)))
      (M * (C - M) * (D - M)) (x + M)) : D < x + 54 * M := by
  have hp : 0 < x := by linarith only [hx, hm]
  have hf : 0 < x + C := by linarith only [hp, hd, hc]
  unfold rate at he
  field_simp at he
  have h₁ : D * (x - M) < x * (x + 3 * M) := by
    apply lt_of_mul_lt_mul_left _ hf.le
    linarith only [he, mul_nonneg (mul_pos hp (add_pos hp hm)).le (sub_nonneg.mpr hc)]
  have h₂ : M < x := by linarith only [hx, hm]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr h₂.le)
  linarith only [h₁, mul_le_mul_of_nonneg_left hx hm.le]

theorem large {b c d j m p q : ℝ} (h : Test b c d j m p q) (hb : b < p)
    (hc : c < d) (hd : 500 * (j - m) ≤ j - d) (hm : m < j)
    (hy : 500 * (j - m) ≤ q - j) (hx : 27 * (j - m) ≤ 25 * (p - j)) :
    j - d < p - j + 54 * (j - m) := by
  have hp := sub_pos.mpr hm
  have ha : 499 * (j - m) ≤ m - c := by linarith only [hd, hc]
  have h₁ := first hp ha (show 499 * (j - m) ≤ m - d by linarith only [hd]) hx hy
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at h₁
  have hu := h.resolve_left (not_le.mpr h₁)
  have ht : j < p := by linarith only [hm, hx]
  have hr : d < j := by linarith only [hm, hd]
  have hf : 0 < cubic c d j m p := by
    rw [cubic_eq (hm.trans ht)]
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr (hc.trans (hr.trans ht)))
      (sub_pos.mpr (hr.trans ht))) (sub_pos.mpr ht)) (pow_pos (sub_pos.mpr (hm.trans ht)) _)
  have hg := pos_of_mul_pos_right (hf.trans hu) (sub_nonneg.mpr hb.le)
  apply growth hp (sub_pos.mpr hr) (sub_le_sub_left hc.le _) hx
  rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, sub_add_sub_cancel]
  exact hg

end
end SPR.N9.LastWindow
