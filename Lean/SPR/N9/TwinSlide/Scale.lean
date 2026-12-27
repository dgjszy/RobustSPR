import SPR.N9.Coupled.Three

/-!
# When the displaced pole remains high, its multiplier is bounded
-/
namespace SPR.N9.TwinSlide
noncomputable section

open Polynomial Coupled

variable {r a u v q o : ℝ}

theorem exact_scale (M : Move r a u v q o) (hu : u < v) :
    (M.w-u)*(M.k*(M.w-v)-(o-v)) = (u-r)*(o-M.w) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hu.ne)
  linear_combination (M.w-u)*M.next - (M.w-v)*M.first

theorem gain (M : Move r a u v q o) (hr : 0 < r) (ru : r < u) (hu : u < v)
    (vq : v < q) (high : o-M.w ≤ M.w-v) :
    M.k*(M.w-v) < o := by
  have hw := vq.trans M.pw
  have hy := mul_le_mul_of_nonneg_left high (sub_pos.mpr ru).le
  have hz := mul_lt_mul (show u-r < v by linarith) (sub_le_sub_left hu.le M.w)
    (sub_pos.mpr hw) (hr.trans (ru.trans hu)).le
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (hu.trans hw)).le
  linarith only [hy,hz,exact_scale M hu]

end
end SPR.N9.TwinSlide
