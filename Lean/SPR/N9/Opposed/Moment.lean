import SPR.N9.Opposed.Weights

/-!
# A single distribution controls the value, curvature and cubic coefficient
-/

namespace SPR.N9.Opposed

noncomputable section


namespace Weights

variable (m : Weights) {t : ℝ}

theorem pos : 0 ≤ m.mean := by
  unfold mean
  linarith only [m.h₁,m.h₂,m.h₃,m.h₄]

theorem nonneg (ht : 0 < t) : 0 ≤ m.first t := mul_nonneg m.pos ht.le

theorem support {z : ℝ} (hz : 0 < z) : 1 + m.mean * (z-1) ≤ m.atPoint z := by
  have h₂ := mul_nonneg m.h₂ (sq_nonneg (z-1))
  have h₃ := mul_nonneg (mul_nonneg m.h₃ (sq_nonneg (z-1))) (show 0 ≤ z+2 by positivity)
  have h₄ := mul_nonneg (mul_nonneg m.h₄ (sq_nonneg (z-1)))
    (show 0 ≤ z^2+2*z+3 by positivity)
  unfold atPoint mean
  linarith only [m.sum,h₂,h₃,h₄]

theorem increasing {z : ℝ} (hz : 0 < z) (he : z < 1) : m.atPoint z ≤ 1 := by
  have aux (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : x*z^n ≤ x :=
    mul_le_of_le_one_right hx (pow_le_one₀ hz.le he.le)
  unfold atPoint
  linarith only [m.sum,mul_le_of_le_one_right m.h₁ he.le,aux 2 m.h₂,aux 3 m.h₃,aux 4 m.h₄]

private theorem spread (z : ℝ) :
    0 ≤ m.base + m.mean - 2*m.mean*z + z^2 := by
  unfold base mean
  linarith only [congrArg (fun r : ℝ ↦ r*z^2) m.sum,
    mul_nonneg m.h₀ (sq_nonneg z),mul_nonneg m.h₁ (sq_nonneg (1-z)),
    mul_nonneg m.h₂ (sq_nonneg (2-z)),mul_nonneg m.h₃ (sq_nonneg (3-z)),
    mul_nonneg m.h₄ (sq_nonneg (4-z))]

theorem variance (t : ℝ) : m.second t ≤ m.first t * t := by
  unfold second first
  linarith only [mul_nonneg (m.spread m.mean) (sq_nonneg t)]

private theorem cubic_bound (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ (4+z)*(m.base+m.mean-2*m.mean*z+z^2) -
      (m.last+3*m.base+m.mean-2*z*(m.base+m.mean)+m.mean*z^2) := by
  have aux {x i : ℝ} (h : 0 ≤ x) (hi : i ≤ 4) :
      0 ≤ x*(i-z)^2*(4+z-i) := mul_nonneg (mul_nonneg h (sq_nonneg _)) (by linarith)
  have he := congrArg (fun r : ℝ ↦ r*z^2*(4+z)) m.sum
  dsimp only at he
  unfold last base mean
  linarith only [he, aux m.h₀ (show (0:ℝ) ≤ 4 by norm_num),
    aux m.h₁ (show (1:ℝ) ≤ 4 by norm_num), aux m.h₂ (show (2:ℝ) ≤ 4 by norm_num),
    aux m.h₃ (show (3:ℝ) ≤ 4 by norm_num), aux m.h₄ le_rfl]

theorem ceiling (ht : 0 < t) {j : ℝ} (hj : t / 2 ≤ j) :
    m.third t + j*m.second t ≤ m.first t*t*(t+j) := by
  have h := mul_nonneg (sub_nonneg.mpr (m.variance t)) (sub_nonneg.mpr hj)
  have k := mul_nonneg (m.cubic_bound m.mean m.pos) (pow_pos ht 3).le
  unfold third
  unfold second first at h ⊢
  linarith only [h,k]

end Weights

end
end SPR.N9.Opposed

