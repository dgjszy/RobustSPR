import SPR.N8.Grid33.Basic

/-!
# Open sign regions of split cubics and quartics
-/

namespace SPR.N8.Grid33

noncomputable section

open Polynomial General General.RadiusBound Five


variable {a b c d x : ℝ}

theorem twoNeg (hab : a < b) (h : (a - x) * (b - x) < 0) : a < x ∧ x < b := by
  rcases mul_neg_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact False.elim ((sub_neg.mp h₂).not_ge (sub_pos.mp h₁ |>.trans hab).le)
  · exact ⟨sub_neg.mp h₁, sub_pos.mp h₂⟩

theorem twoPos (h : 0 < (a - x) * (b - x)) : x < a ∨ b < x := by
  rcases mul_pos_iff.mp h with ⟨h₁, _⟩ | ⟨_, h₂⟩
  · exact .inl (sub_pos.mp h₁)
  · exact .inr (sub_neg.mp h₂)

theorem threeNeg (hab : a < b) (h : (a - x) * (b - x) * (c - x) < 0) :
    (a < x ∧ x < b) ∨ c < x := by
  rcases mul_neg_iff.mp h with ⟨_, h₂⟩ | ⟨h₁, _⟩
  · exact .inr (sub_neg.mp h₂)
  · exact .inl (twoNeg hab h₁)

theorem threePos (hab : a < b) (hbc : b < c) (h : 0 < (a - x) * (b - x) * (c - x)) :
    x < a ∨ (b < x ∧ x < c) := by
  rcases mul_pos_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact (twoPos h₁).imp_right fun hx => ⟨hx, sub_pos.mp h₂⟩
  · exact False.elim ((sub_neg.mp h₂).not_ge ((twoNeg hab h₁).2.trans hbc).le)

theorem fourNeg (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h : (a - x) * (b - x) * (c - x) * (d - x) < 0) : (a < x ∧ x < b) ∨ (c < x ∧ x < d) := by
  rcases mul_neg_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have h₃ := (threePos hab hbc h₁).elim (fun ha => ha.trans (hab.trans hbc)) And.right
    exact False.elim ((sub_neg.mp h₂).not_ge (h₃.trans hcd).le)
  · exact (threeNeg hab h₁).imp_right fun hx => ⟨hx, sub_pos.mp h₂⟩

theorem fourPos (hab : a < b) (hbc : b < c)
    (h : 0 < (a - x) * (b - x) * (c - x) * (d - x)) : x < a ∨ (b < x ∧ x < c) ∨ d < x := by
  rcases mul_pos_iff.mp h with ⟨h₁, _⟩ | ⟨_, h₂⟩
  · exact (threePos hab hbc h₁).imp_right Or.inl
  · exact .inr (.inr (sub_neg.mp h₂))

end
end SPR.N8.Grid33
