import SPR.N9.Tilt.Factor

/-!
# The final inequality for the exceptional second quadratic
-/

namespace SPR.N9.Tilt

open Polynomial SPR.N8.Twin

noncomputable section



variable {C A D Y U V J G : ℝ}

/-- The terminal logarithmic derivative bounds the relative distance to d. -/
theorem terminal (hp : 0 < C) (hd : 0 < D) (hy : D < Y)
    (hu : 0 < U) (hv : U < V) (hv' : V < D) (ha : 0 < A) (ha' : A < C)
    (h : 8 / (3 * (Y + A)) <
      1 / Y + 1 / (Y - D) + 4 / (Y + C) - 2 / (Y - U) - 2 / (Y - V)) :
    Y * (2 * Y + 6 * C) < D * (5 * Y + 9 * C) := by
  have ht := hd.trans hy
  have h₁ : 8/(3*(Y+C)) ≤ 8/(3*(Y+A)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
  have h₂ : 2/Y ≤ 2/(Y-U) :=
    div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr (hv.trans (hv'.trans hy)))
      (sub_le_self _ hu.le)
  have h₃ : 2/Y ≤ 2/(Y-V) :=
    div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr (hv'.trans hy))
      (sub_le_self _ (hu.trans hv).le)
  have h₄ : 3/Y - 4/(3*(Y+C)) < 1/(Y-D) := by
    simp only [div_mul_eq_div_div] at h h₁ ⊢
    simp only [div_eq_mul_inv] at h h₁ h₂ h₃ ⊢
    norm_num at h h₁ h₂ h₃ ⊢
    linarith only [h,h₁,h₂,h₃]
  have h₅ := sub_pos.mpr hy
  field_simp at h₄
  linarith only [h₄]

private theorem positive (hc : 0 < C) (hy : 0 < Y) :
    (5*Y+9*C)^2 * (C*(2*C+Y)) < (2*Y+6*C)^2 * (3*C+Y)^2 := by
  rw [← sub_pos,show (2*Y+6*C)^2 * (3*C+Y)^2 - (5*Y+9*C)^2 * (C*(2*C+Y)) =
    162*C^4 + 171*C^3*Y + 76*C^2*Y^2 + 23*C*Y^3 + 4*Y^4 by ring]
  positivity

theorem barrier (hc : 0 < C) (hy : 0 < Y) (hd : 0 < D) (hg : D < G)
    (hj : 3 * C + Y < J) (ht : Y * (2 * Y + 6 * C) < D * (5 * Y + 9 * C))
    (hm : D * G * J ^ 2 < C * (2 * C + Y) * Y ^ 2) : False := by
  have hf : D^2 * (3*C+Y)^2 < C*(2*C+Y)*Y^2 := by
    apply lt_trans _ hm
    rw [sq D]
    gcongr
  have h₁ := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ht (by positivity) (by decide : 2 ≠ 0))
    (sq_pos_of_pos (show 0 < 3*C+Y by positivity))
  have h₂ := mul_lt_mul_of_pos_right hf (sq_pos_of_pos (show 0 < 5*Y+9*C by positivity))
  linarith only [h₁,h₂,mul_lt_mul_of_pos_right (positive hc hy) (sq_pos_of_pos hy)]

end
end SPR.N9.Tilt

