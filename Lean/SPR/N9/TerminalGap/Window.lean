import Mathlib.Tactic

/-!
# A sharp comparison on two bounded intervals

The variable y is the terminal distance to the weak root. The same
cubic and quartic inequalities apply on both physical orientations.
-/
namespace SPR.N9.TerminalGap
noncomputable section
variable {y d : ℝ}

def window (y d : ℝ) :=
  2*y*(1/(y+d) - 5/(5*y+8*d) + 1/(y+4*d))

theorem short_window (hy : 0 < y) (hd : 0 < d) (h : 6 * y ≤ d) :
    window y d ≤ 1/5 := by
  have hz := sub_nonneg.mpr h
  have e : 0 ≤ 1065*y^3 + 1649*y^2*(d-6*y) + 436*y*(d-6*y)^2 + 32*(d-6*y)^3 := by
    positivity
  unfold window
  field_simp
  linarith only [e]

theorem middle_window (hy : 0 < y) (hd : 0 < d) (h₁ : d ≤ 6 * y) (h₂ : y ≤ 2 * d) :
    window y d ≤ (9 * y - d) / (9 * y + d) := by
  let u := 2*d-y
  let v := 6*y-d
  have hu : 0 ≤ u := sub_nonneg.mpr h₂
  have hv : 0 ≤ v := sub_nonneg.mpr h₁
  have e : 0 ≤ 3195*u^4 + 91230*u^3*v + 57727*u^2*v^2 + 10368*u*v^3 + 36*v^4 := by
    positivity
  unfold u v at e
  unfold window
  field_simp
  linarith only [e]

end
end SPR.N9.TerminalGap
