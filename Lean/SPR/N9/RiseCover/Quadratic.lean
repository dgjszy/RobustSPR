import SPR.N9.RiseCover.Upper

/-!
# Homogeneous quadratic at the reciprocal node

Keep the positive factor U = 1 − P u throughout. Completing the
square directly in (U,u) avoids dividing by a moving node.
-/

noncomputable section
namespace SPR.N9.RiseCover

theorem envelope {x y l q : ℝ} (c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 < q) :
    c * x ^ 2 + l * y * x - q * y ^ 2 ≤ (c + max 0 l ^ 2 / (4 * q)) * x ^ 2 := by
  have hi := mul_le_mul_of_nonneg_right (le_max_right 0 l) (mul_nonneg hy hx)
  rw [add_mul,div_mul_eq_mul_div]
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 4 * q)]
  linarith only [sq_nonneg (max 0 l * x - 2 * q * y),
    mul_le_mul_of_nonneg_right hi hq.le]

namespace Cell
variable (b : Cell ℝ)

theorem expand (u : ℝ) (hp : 0 < b.C) :
    b.C * pair b.slope (b.high u) (b.X - u) =
      b.constant * (1 - b.P * u) ^ 2 + b.linear * u * (1 - b.P * u) -
        b.quadratic * u ^ 2 := by
  have ha : b.C * b.high u = b.A * (1 - b.P * u) - b.B * u := by
    rw [Cell.high,Cell.A,Cell.B]
    field_simp
    ring
  have hx : b.X - u = b.X * (1 - b.P * u) - b.Y * u := by rw [Cell.Y]; ring
  unfold pair constant linear quadratic
  rw [hx]
  linear_combination (1 - b.slope * (b.X * (1 - b.P * u) - b.Y * u)) * ha

theorem cap_eq : cap b.d b.rate b.E = b.slope := by
  unfold cap rate slope
  congr 2
  ring

end Cell

namespace Inside
variable {s : State} {b : Cell ℝ} (h : Inside s b)
include h

theorem positive_quad : 0 < b.quadratic := by
  have hb : 0 < b.B := add_pos_of_pos_of_nonneg
    (mul_pos h.Cp (sub_pos.mpr h.up_lt)) (mul_nonneg h.Fn h.nd)
  have hm : 0 ≤ b.slope := le_min zero_le_one (add_nonneg h.nd
    (mul_nonneg (mul_pos (div_pos h.Ep (add_pos one_pos h.up_pos)) h.y_pos).le
      (by
        split
        · exact zero_le_one
        exact h.y_pos.le)))
  exact add_pos_of_pos_of_nonneg (mul_pos h.up_pos (add_pos hb (mul_pos h.Cp h.y_pos)))
    (mul_nonneg (mul_nonneg hm hb.le) h.y_pos.le)

theorem quad_le (q : Charge s) :
    b.C * pair b.slope (b.high q.u) (b.X - q.u) ≤ b.ceiling * (1 - b.P * q.u) ^ 2 := by
  rw [Cell.expand b _ h.Cp]
  exact envelope b.constant (h.posU q).le q.up.le h.positive_quad

end Inside
end SPR.N9.RiseCover
end
