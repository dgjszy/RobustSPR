import SPR.N9.Opposed.Moment

/-!
# Uniform lower bounds on both moments of a quartic
-/

namespace SPR.N9.Opposed

noncomputable section


namespace Weights

variable (m : Weights) {t : ℝ}

theorem first_cap (ht : t < 1) : m.first t ≤ 4 := by
  have hi := mul_le_of_le_one_right m.pos ht.le
  unfold first
  refine hi.trans ?_
  unfold mean
  linarith only [m.sum,m.h₀,m.h₁,m.h₂,m.h₃]

theorem factorial (hs : 0 < t) (ht : t < 1) :
    m.base*t^2 ≤ 3*m.first t := by
  have he : m.base ≤ 3*m.mean := by
    unfold base mean
    linarith only [m.h₁,m.h₂,m.h₃]
  unfold first
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg t),
    mul_nonneg m.pos (mul_nonneg hs.le (sub_nonneg.mpr ht.le))]

theorem sq_floor (hs : 0 < t) (ht : t < 1) : -(9/4) ≤ m.second t := by
  unfold second
  linarith only [m.factorial hs ht,sq_nonneg (m.first t-3/2)]

theorem cube_floor (hs : 0 < t) (ht : t < 1) : -(27/2) ≤ m.third t := by
  have hv : 0 ≤ m.last := by unfold last; linarith only [m.h₃,m.h₄]
  have he := m.nonneg hs
  unfold third second
  linarith only [mul_le_mul_of_nonneg_left (m.factorial hs ht) he,
    mul_nonneg hv (pow_pos hs 3).le, mul_nonneg (sq_nonneg (m.first t-3))
      (show 0 ≤ m.first t+3/2 by positivity)]

end Weights

end
end SPR.N9.Opposed

