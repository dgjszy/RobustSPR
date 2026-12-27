import Mathlib.Tactic

/-!
# Alternating five ordered factors cost at most one affine factor
-/

namespace SPR.N9.Beam

noncomputable section


variable {m d i j k l : ℝ}

/-- Suppressing a consecutive pair preserves the initial slope and raises the value. -/
theorem suppress (h : i < d) (g : j < i) (m : ℝ) :
    (1 - d * m) * (1 - j * m) ≤ (1 - i * m) * (1 - (d - i + j) * m) := by
  linarith only [mul_nonneg (mul_pos (sub_pos.mpr h) (sub_pos.mpr g)).le (sq_nonneg m)]

theorem five (hd : d < 1) (hi : i < d) (hj : j < i) (hk : k < j) (hl : l < k)
    (hm : 0 < m) (hm' : m < 1) :
    (1 - d * m) * (1 - j * m) * (1 - l * m) ≤
      (1 - i * m) * (1 - k * m) * (1 - (d - i + j - k + l) * m) := by
  have h (x : ℝ) (hx : x < 1) : 0 < 1 - x * m := sub_pos.mpr
    ((mul_lt_mul_of_pos_right hx hm).trans_eq (one_mul m) |>.trans hm')
  apply (mul_le_mul_of_nonneg_right (suppress hi hj m)
    (h _ (hl.trans (hk.trans (hj.trans (hi.trans hd))))).le).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (suppress (by linarith only [hi,hk]) hl m)
    (h _ (hi.trans hd)).le

end
end SPR.N9.Beam

