import SPR.N8.Stack.Series

/-!
# Extending to any upper endpoint, in reciprocal coordinates
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

namespace Secant

variable {s a b c t p e f g m : ℝ}

private theorem homogenize (hs : 0 < s)
    (h : series e f g m (1 / s - 1) < (p - 1) * (p + (1 / s - 1) * series e f g m (1 / s - 1))) :
    let u := 1-s
    let v := e*s^3+f*u*s^2+g*u^2*s+m*u^3
    s * v < (p - 1) * (p * s ^ 4 + u * v) := by
  have he : 1/s-1 = (1-s)/s := by field_simp
  have hv : series e f g m (1/s-1)*s^3 =
      e*s^3+f*(1-s)*s^2+g*(1-s)^2*s+m*(1-s)^3 := by
    rw [he]
    unfold series
    field_simp
  dsimp only
  rw [← hv]
  have hz := mul_lt_mul_of_pos_right h (pow_pos hs 4)
  generalize series e f g m (1/s-1) = y at hz ⊢
  field_simp at hz
  linarith only [mul_lt_mul_of_pos_right hz (pow_pos hs 3)]

theorem monotone (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (hs : 0 < s) (hu : t ≤ 1 / s - 1) (h : wins t (size a b c) (prod a b c t)) :
    Stack.tangent a b c s := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coefficient ha hb hc
  rw [expansion] at h
  have he := propagate ht hu (by unfold size; positivity)
    (by unfold second; positivity) (by unfold third; positivity)
    (by unfold fourth; positivity) (by unfold fifth; positivity) h₁ h₂ h₃ h₄ h
  exact homogenize hs he

end Secant

end
end SPR.N8.Stack
