import SPR.N9.TwinSlide.Scale

/-!
# The opposite interpolation identity retains the first node
-/
namespace SPR.N9.TwinSlide
open Coupled

variable {r a u v q o : ℝ}

/-- The third upper odd root is past v. Its contribution to the cubic
coefficient pays for the extra length incurred by using u instead of v. -/
theorem first_gain (M : Move r a u v q o) (hr : 0 < r) (ru : r < u) (hu : u < v)
    (vq : v < q) (high : o-M.w ≤ M.w-v) :
    M.k*(M.w-u) < v+o := by
  have h : (M.w-v)*(M.k*(M.w-u)-(o-u)) = (v-r)*(o-M.w) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hu.ne)
    linear_combination (M.w-u)*M.next - (M.w-v)*M.first
  have hw := sub_pos.mpr (vq.trans M.pw)
  have hy := mul_le_mul_of_nonneg_left high (sub_pos.mpr (ru.trans hu)).le
  apply lt_of_mul_lt_mul_left _ hw.le
  linarith only [h,hy,mul_pos hw (add_pos hr (hr.trans ru))]

end SPR.N9.TwinSlide
