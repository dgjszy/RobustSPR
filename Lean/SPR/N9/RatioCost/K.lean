import Mathlib.Tactic

/-!
# A two-point test for the entire fourth-position factor
-/
namespace SPR.N9.RatioCost
noncomputable section

/-- The same symmetric expression tests the derivative and the finite gap. -/
def test (D x y : ℝ) := D * (1 - x * y) - x - y + 2 * x * y

theorem test_lower {D x y u v : ℝ} (h : 0 < test D x y)
    (hy : 0 < y) (hy' : y < D) (hu : 0 < u) (hu' : u < D)
    (ux : u < x) (vy : v < y) : 0 < test D u v := by
  have ht : 0 < 1 - 2 * y + D * y := by
    linarith only [sq_nonneg (1 - y),mul_pos hy (sub_pos.mpr hy')]
  have hs : 0 < 1 - 2 * u + D * u := by
    linarith only [sq_nonneg (1 - u),mul_pos hu (sub_pos.mpr hu')]
  unfold test at h ⊢
  linarith only [h,mul_pos ht (sub_pos.mpr ux),mul_pos hs (sub_pos.mpr vy)]

theorem test_of_ratio {D F G : ℝ} (h : G < F)
    (hi : (D - G) * (1 - F) ^ 2 * G < (D - F) * (1 - G) ^ 2 * F) :
    0 < test D F G := by
  apply pos_of_mul_pos_right _ (sub_pos.mpr h).le
  unfold test
  linarith only [hi]

theorem factor_gt {D B H V : ℝ} (h : 0 < test D B H)
    (hb : 0 < B) (hh : 0 < H) (hd : D < 1) (hv : 0 < V) (hu : V < 1) :
    (1 - H) * (1 - B) * V * (V - D) < (V - H) * (V - B) * (1 - D) := by
  have h₁ := mul_pos (sub_pos.mpr hu) (mul_pos hv h)
  have h₂ := mul_pos (pow_pos (sub_pos.mpr hu) 2)
    (mul_pos (mul_pos hb hh) (sub_pos.mpr hd))
  unfold test at h₁
  linarith only [h₁,h₂]

end
end SPR.N9.RatioCost
