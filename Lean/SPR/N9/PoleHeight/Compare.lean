import SPR.N9.PoleHeight.Divided

/-!
# A ceiling on the early product at the first weak pole

The same three readings are compared against a monic quadratic.
The middle denominator is negative.
-/
namespace SPR.N9.PoleHeight
noncomputable section

variable {c d j γ δ : ℝ}

/-- A smaller middle value and a larger last value leave less at the first pole. -/
theorem first {C D J : ℝ} (cd : c < d) (dj : d < j)
    (triang : tri c d j C D J ≤ 1)
    (hd : D < (d - γ) * (d - δ)) (hj : (j - γ) * (j - δ) ≤ J) :
    C < (c - γ) * (c - δ) := by
  have h0 (t : ℝ) : t ^ 2 + (-(γ + δ)) * t + γ * δ = (t - γ) * (t - δ) := by ring
  have hx := regular cd dj (-(γ + δ)) (γ * δ)
  simp_rw [h0] at hx
  have h₁ := mul_pos_of_neg_of_neg (sub_neg.mpr cd) (sub_neg.mpr (cd.trans dj))
  have h₂ := mul_neg_of_pos_of_neg (sub_pos.mpr cd) (sub_neg.mpr dj)
  have h₃ := mul_pos (sub_pos.mpr (cd.trans dj)) (sub_pos.mpr dj)
  have hh := (div_lt_div_iff_of_pos_right (neg_pos.mpr h₂)).mpr hd
  simp only [div_neg, neg_lt_neg_iff] at hh
  have hl := div_le_div_of_nonneg_right hj h₃.le
  unfold tri at triang hx
  apply (div_lt_div_iff_of_pos_right h₁).mp
  linarith only [hh, hl, triang, hx]

/-- A nonnegative total displacement suffices. This comparison allows the
two rightmost roots to be unordered and permits their coincidence. -/
theorem product {r s a b ρ π t : ℝ} (ra : r < a) (aρ : a < ρ) (ρb : ρ < b)
    (bs : b < s) (bπ : b < π) (st : s < t) (πt : π < t)
    (hsum : 2 * (a + b) ≤ r + s + ρ + π) :
    (t - r) * (t - s) * (t - ρ) * (t - π) < (t - a) ^ 2 * (t - b) ^ 2 := by
  let y := (t - s) * (t - π)
  have h₁ : 0 < y := mul_pos (sub_pos.mpr st) (sub_pos.mpr πt)
  have h₂ : 0 < t - a := sub_pos.mpr (aρ.trans (ρb.trans (bs.trans st)))
  have left : (t - r) * (t - ρ) < (t - a) ^ 2 + (2 * a - r - ρ) * (t - a) := by
    linarith only [mul_pos (sub_pos.mpr ra) (sub_pos.mpr aρ)]
  have pay : (s + π - 2 * b) * (t - π) ≤ (t - b) ^ 2 - y := by
    unfold y
    linarith only [sq_nonneg (π - b)]
  have cost : y * (s + π - 2 * b) ≤ ((t - b) ^ 2 - y) * (t - a) := by
    have d0 : 0 < s + π - 2 * b := by linarith only [bs, bπ]
    apply le_trans _ (mul_le_mul_of_nonneg_right pay h₂.le)
    unfold y
    linarith only [mul_nonneg (mul_nonneg d0.le (sub_pos.mpr πt).le)
      (sub_nonneg.mpr (aρ.trans (ρb.trans bs)).le)]
  have left' : (t - r) * (t - ρ) < (t - a) ^ 2 + (s + π - 2 * b) * (t - a) :=
    left.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by linarith only [hsum]) h₂.le))
  rw [mul_right_comm (t - r), mul_assoc ((t - r) * (t - ρ))]
  change (t - r) * (t - ρ) * y < _
  linarith only [mul_lt_mul_of_pos_right left' h₁, mul_le_mul_of_nonneg_right cost h₂.le]

end
end SPR.N9.PoleHeight
