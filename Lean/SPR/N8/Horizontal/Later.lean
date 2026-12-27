import SPR.N8.Horizontal.Quadratic

/-!
# The strict late-radius estimate

The centre lies strictly to the right of the last contact. The real
quadratic is therefore a square plus a nonnegative constant.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Twin

namespace Image

variable {B : Pair} {c d m e : ℝ} (h : Image B c d m e)

theorem late_pos {t : ℝ} (hp : 0 < t) (ht : t < B.m) :
    0 < B.val t :=
  (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.ne)).trans_le (B.lower (hp.trans ht).le _)

include h in
theorem later {y : ℝ} (hp : 0 < c) (hc : c < d) (hd : d < y) (hy : y < B.m) :
    1 ≤ m ∧ m ≤ e ∧ e < chi c d y := by
  have ht := hd.trans hy
  have hv := B.bound (hp.trans (hc.trans ht)).le
  have h₁ := sub_pos.mpr hc
  have h₂ := sub_pos.mpr hd
  have h₃ := sub_pos.mpr hy
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ h.dp
    linarith only [h.middle,mul_pos h₁ (sub_pos.mpr ht)]
  · apply le_of_sq_le_sq _ h.ep.le
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos h.dp)
    rw [← mul_pow,h.mx,pow_two (B.val d),← mul_assoc,h.sq]
    unfold Pair.val quad mixed
    linarith only [mul_nonneg (sq_nonneg (d-c)) (sub_nonneg.mpr hv)]
  · have he : (B.m-c)*(y-d) < (y-c)*(B.m-d) := by linarith only [mul_pos h₁ h₃]
    have he' := pow_lt_pow_left₀ he (mul_nonneg (sub_nonneg.mpr (hc.trans ht).le) h₂.le)
      (by decide : (2:ℕ) ≠ 0)
    have hz := sub_nonneg.mpr (pow_le_pow_left₀ h₂.le (sub_le_sub_left hc.le y) 2)
    rw [chi,lt_div_iff₀ h₂]
    apply lt_of_pow_lt_pow_left₀ 2 (sub_nonneg.mpr (hc.trans hd).le)
    apply lt_of_mul_lt_mul_right _ h.dp.le
    rw [mul_pow,mul_right_comm,h.sq]
    unfold Pair.val quad
    linarith only [he',mul_nonneg hz (sub_nonneg.mpr hv)]

end Image

end
end SPR.N8.Horizontal
