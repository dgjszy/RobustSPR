import Mathlib.Tactic

/-!
# Eliminate the two true odd values without rescaling either polynomial
-/
namespace SPR.N9.VContact
noncomputable section

variable {B H V S C X E A F x y D : ℝ}

theorem pair (h₁ : V < S) (h₂ : S < C) (h₃ : H < B) (h₄ : B < 1)
    (h₅ : V < X) (h₆ : X < E) (hf : 0 < F)
    (ha : F * (y / x * (1 + (x - y))) < A)
    (h : (S - V) * (1 - H) * (1 - B) * (E - V) * A <
       (C - V) * (1 - D) * (X - V) * F) :
    (1 - H) * (1 - B) * ((S - V) / (C - V)) * (1 + (x - y)) *
      ((E - V) / (X - V) * (y / x)) < 1 - D := by
  have hp := mul_pos (mul_pos (mul_pos (sub_pos.mpr h₁)
    (sub_pos.mpr (h₃.trans h₄))) (sub_pos.mpr h₄)) (sub_pos.mpr (h₅.trans h₆))
  have hr := (mul_lt_mul_of_pos_left ha hp).trans h
  apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos (sub_pos.mpr (h₁.trans h₂))
    (sub_pos.mpr h₅)) hf).le
  have hc := (sub_pos.mpr (h₁.trans h₂)).ne'
  have hx := (sub_pos.mpr h₅).ne'
  convert hr using 1
  · field_simp
  ring

theorem low {t : ℝ} (hl : V < 1) (hs : 1 < S) (hc : S < C)
    (h : (C - S) / (C - 1) < 1 / (1 + t)) :
    t / (1 + t) < (S - V) / (C - V) := by
  have h₁ := sub_pos.mpr (hs.trans hc)
  have h₂ := sub_pos.mpr (hl.trans (hs.trans hc))
  by_cases ht : 1 + t = 0
  · rw [ht,div_zero]
    exact div_pos (sub_pos.mpr (hl.trans hs)) h₂
  have e : t / (1 + t) = 1 - 1 / (1 + t) := by field_simp; ring
  have e' : (S - 1) / (C - 1) = 1 - (C - S) / (C - 1) := by field_simp; ring
  refine lt_trans (b := (S - 1) / (C - 1)) ?_ ?_
  · rw [e,e']
    exact sub_lt_sub_left h _
  rw [div_lt_div_iff₀ h₁ h₂]
  linarith only [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hc)]

end
end SPR.N9.VContact
