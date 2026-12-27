import SPR.General.QuarticLift.Rows

/-!
# Excluding a root escaping into the closed right half plane
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {R P B ε : ℝ} {z c : ℂ}

/-- The ratio in front of the pole at infinity has real part at least one. -/
private theorem norm_bound (hz : 0 ≤ z.re) (hr : 0 ≤ R) (hp : 0 ≤ P) (he : 0 ≤ ε) :
    1 ≤ ‖1 + (R : ℂ) * z⁻¹ + (P : ℂ) * ε * z‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
    ← Complex.ofReal_mul, Complex.inv_re]
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (mul_nonneg hr (div_nonneg hz (Complex.normSq_nonneg z))))
    (mul_nonneg (mul_nonneg hp he) hz)

private theorem oppose (hz : 0 ≤ z.re) (he : 0 ≤ ε) (x : ℂ)
    (hx : x = B + (ε : ℂ) * z ^ 2) (hs : 2 * ‖x‖ < B) :
    (z * x).re ≤ 0 := by
  have h : 2 * x.re < B := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm x) (by norm_num : (0 : ℝ) ≤ 2)) hs
  have hid : (z * x).re = (2 * x.re - B - ε * (z.re ^ 2 + z.im ^ 2)) * z.re := by
    rw [hx]
    simp only [pow_two, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.add_im]
    ring
  rw [hid]
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((sub_neg.mpr h).le.trans (by positivity))) hz

/-- Write x = B + ε z² and M = B(R - PB) - c. A large right-half-plane
root would have small x, yet the real part of zx would be positive. -/
theorem escape (hz : 0 ≤ z.re) (hne : z ≠ 0) (hr : 0 < R - P * B) (hp : 0 < P)
    (he : 0 < ε) (h :
      c + R * ((ε : ℂ) * z ^ 2) + P * ((ε : ℂ) * z ^ 2) ^ 2 + z * (B + (ε : ℂ) * z ^ 2) = 0) :
    ∃ x : ℂ, ‖x‖ ≤ ‖z⁻¹ * ((B : ℂ) * (R - P * B) - c)‖ ∧
      (B ≤ 2 * ‖x‖ ∨ ((B : ℂ) * (R - P * B) - c - (R - 2 * P * B) * x - P * x ^ 2).re ≤ 0) := by
  let x := (B : ℂ) + (ε : ℂ) * z ^ 2
  let M := (B : ℂ) * (R - P * B) - c
  have hm : z * x = M - (R - 2 * P * B) * x - P * x ^ 2 := by
    dsimp only [x, M]
    linear_combination h
  have hd : x * (1 + ((R - P * B : ℝ) : ℂ) * z⁻¹ + (P : ℂ) * ε * z) = z⁻¹ * M := by
    push_cast
    apply mul_right_cancel₀ hne
    rw [mul_assoc z⁻¹ M z, mul_comm M z, inv_mul_cancel_left₀ hne]
    conv_lhs => rw [mul_assoc, add_mul _ _ z, add_mul _ _ z, mul_assoc _ z⁻¹, inv_mul_cancel₀ hne]
    dsimp only [x, M]
    linear_combination h
  refine ⟨x, ?_, ?_⟩
  · change ‖x‖ ≤ ‖z⁻¹ * M‖
    rw [← hd, norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg x) (norm_bound hz hr.le hp.le he.le)
  by_cases hs : 2 * ‖x‖ < B
  · right
    change (M - (R - 2 * P * B) * x - P * x ^ 2).re ≤ 0
    rw [← hm]
    exact oppose hz he.le x rfl hs
  exact Or.inl (le_of_not_gt hs)

end
end SPR.General.QuarticLift
