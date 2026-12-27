import SPR.N9.GapCost.Inverse

/-!
# A strict threshold for the whole fourth-band pair

Only the positive part of the difference of the square roots is
charged. The cutoff also works at equality of the two radicands.
-/
namespace SPR.N9.GapCost
noncomputable section
open GapRatio

variable {s u v d h k A B : ℝ}

def rebate (D C : ℝ) := max 0 (Real.sqrt D - Real.sqrt C) ^ 2

theorem rebate_zero {D C : ℝ} (h : D ≤ C) : rebate D C = 0 := by
  rw [rebate,max_eq_left (sub_nonpos.mpr (Real.sqrt_le_sqrt h)),zero_pow (by decide)]

theorem cap (hs : s < u) (hd : u < d) (ha : 0 ≤ A) :
    (u - s) * (1 - A / (d - u)) ≤ rebate (d - s) A := by
  rcases le_total (d - s) A with h|h
  · rw [rebate_zero h]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hs).le
      (sub_nonpos.mpr ((one_le_div (sub_pos.mpr hd)).mpr ((sub_le_sub_left hs.le d).trans h)))
  have hp := sub_pos.mpr (hs.trans hd)
  have he := Real.sq_sqrt hp.le
  have he' := Real.sq_sqrt ha
  rw [rebate,max_eq_right (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
  have hh := sub_pos.mpr hd
  field_simp
  nlinarith only [sq_nonneg (d - u - Real.sqrt (d - s) * Real.sqrt A),
    congrArg (fun t : ℝ => t * (d - u)) he,
    congrArg (fun t : ℝ => t * (d - u)) he',
    show (Real.sqrt (d - s)) ^ 2 * (Real.sqrt A) ^ 2 = (d - s) * A by rw [he,he']]

theorem erased (hs : s < u) (hu : u < v) (hd : v < d) (hh : d < h) (hk : d < k)
    {U V : ℝ} (hp : 0 < U)
    (hdrop : V * tail h k d v < U * tail h k d u)
    (hhead : (v - u) * (1 - B) < (u - s) * (V / U - 1)) :
    (1 - B) * tail h k d v < rebate (d - s) ((h - d) * (k - d) / (d - v)) := by
  have ht : V / U * tail h k d v < tail h k d u := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp,mul_comm _ U]
    exact hdrop
  have hw := mul_lt_mul_of_pos_left ht (sub_pos.mpr hs)
  have he := mul_lt_mul_of_pos_right hhead (tp hh hk hd)
  have hl : (1 - B) * tail h k d v < (u - s) * (1 - ((h - d) * (k - d) / (d - v)) /
      (d - u)) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hu).le
    linarith only [he,hw,congrArg (fun z : ℝ => (u - s) * z)
      (tail_difference (h := h) (k := k) hu hd)]
  exact hl.trans_le (cap hs (hu.trans hd)
    (div_pos (mul_pos (sub_pos.mpr hh) (sub_pos.mpr hk)) (sub_pos.mpr hd)).le)

end
end SPR.N9.GapCost
