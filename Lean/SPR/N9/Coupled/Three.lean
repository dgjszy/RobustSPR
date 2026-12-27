import SPR.N9.Coupled.Two

/-!
# The third value can only improve
-/
namespace SPR.N9.Coupled
noncomputable section

open Polynomial Bands Ratio Shift

variable {r a u v p o : ℝ}
namespace Move
variable (M : Move r a u v p o)
theorem pos : 0 < M.k := zero_lt_one.trans_le M.gain

theorem outside (uv : u < v) {y : ℝ} (h : v < y) :
    (y-r)*(y-o) ≤ M.k*((y-a)*(y-M.w)) := by
  have eq : M.k*((y-a)*(y-M.w)) - (y-r)*(y-o) = (M.k-1)*(y-u)*(y-v) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr uv.ne)
    linear_combination (y-v)*M.first + (u-y)*M.next
  exact sub_nonneg.mp (eq.symm ▸ (mul_nonneg (mul_nonneg (sub_nonneg.mpr M.gain)
    (sub_pos.mpr (uv.trans h)).le) (sub_pos.mpr h).le) :
    0 ≤ M.k*((y-a)*(y-M.w)) - (y-r)*(y-o))

end Move

end
end SPR.N9.Coupled
