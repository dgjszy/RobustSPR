import SPR.N9.SplitGain.Band

/-!
# Uniform nonnegativity at all closed cuts of the low-root table
-/

namespace SPR.N9.SplitGain

noncomputable section

open Cross.Cone

namespace Cap

variable {a t x w : ℝ}

theorem grid (ha : 0 < a) (ha' : a ≤ 2) (ht : 0 < t) (ht' : t < 1)
    (hx : 0 < x) (hx' : x < 1) (hw : 0 < w) :
    0 ≤ H₀ a t x w ∧ (0 ≤ H₁ a t x w ∨ 0 ≤ H₂ a t x w) := by
  have x₀ : Band x 0 1 1 := band (by decide) (by simpa using hx.le) (by simpa using hx')
  have t₀ : Band t 0 1 2 ∨ Band t 1 2 2 := by
    rcases lt_or_ge (2 * t) 1 with h|h
    · exact Or.inl (band (by decide) (by norm_num; positivity) (by norm_num; linarith))
    exact Or.inr (band (by decide) (by norm_num; linarith) (by norm_num; linarith))
  constructor
  · rcases t₀ with h|h
    · exact certify checked0 ha ha' h x₀ hw.le
    exact certify checked1 ha ha' h x₀ hw.le
  rcases lt_or_ge (11 * x) 8 with h|h
  · left
    have h₀ : Band x 0 8 11 := band (by decide) (by norm_num; positivity) (by norm_num; linarith)
    rcases t₀ with h'|h'
    · exact certify checked2 ha ha' h' h₀ hw.le
    exact certify checked3 ha ha' h' h₀ hw.le
  right
  have h₁ : Band x 8 11 11 := band (by decide) (by norm_num; linarith) (by norm_num; linarith)
  rcases lt_or_ge (3 * t) 1 with h'|h'
  · have h₂ : Band t 0 1 3 := band (by decide) (by norm_num; positivity) (by norm_num; linarith)
    exact certify checked4 ha ha' h₂ h₁ hw.le
  rcases lt_or_ge (2 * t) 1 with h''|h''
  · have h₂ : Band t 2 3 6 := band (by decide) (by norm_num; linarith) (by norm_num; linarith)
    exact certify checked5 ha ha' h₂ h₁ hw.le
  have h₂ : Band t 1 2 2 := band (by decide) (by norm_num; linarith) (by norm_num; linarith)
  exact certify checked6 ha ha' h₂ h₁ hw.le

end Cap
end
end SPR.N9.SplitGain

