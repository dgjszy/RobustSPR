import SPR.N9.TwoPrices.Together

/-!
# Compare all reciprocal distances to the pole immediately preceding the two pins
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

variable {u v s : ℝ}

theorem transfer {a b c d : ℝ} (hb : 0 < b)
    (he : a * d ≤ c * b) : a * b * d ≤ b ^ 2 * c := by
  linarith only [mul_le_mul_of_nonneg_right he hb.le]

theorem earlier {z : ℝ} (hz : z ≤ s) (hs : s < u) (huv : u < v) :
    left z u * left z v * left s v ≤ left z v ^ 2 * left s u := by
  have h := hz.trans_lt hs
  apply transfer (left_pos (h.trans huv))
  have h₁ := sub_pos.mpr hs
  have h₂ := sub_pos.mpr (hs.trans huv)
  have h₃ := sub_pos.mpr h
  have h₄ := sub_pos.mpr (h.trans huv)
  unfold left
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_pos.mpr huv).le]

theorem later {z : ℝ} (hs : s < u) (huv : u < v) (hz : v < z) :
    right z u * right z v * left s v ≤ right z v ^ 2 * left s u := by
  apply transfer (right_pos hz)
  exact (mul_le_mul (one_div_le_one_div_of_le (sub_pos.mpr hz)
    (sub_le_sub_left huv.le z)) (one_div_le_one_div_of_le (sub_pos.mpr hs)
    (sub_le_sub_right huv.le s)) (left_pos (hs.trans huv)).le (right_pos hz).le).trans_eq
      (mul_comm _ _)

end
end SPR.N9.TwoPrices
