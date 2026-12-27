import Mathlib.Tactic

/-!
# A fractional linear estimate on the positive part
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

variable {A B P a b : ℝ}

/-- Move A and P down proportionally until P reaches B. The hypothesis
on the two denominators is already forced by the chord. -/
theorem shrink (hp : 0 < P) (hb : 0 < B) (h₁ : B < P) (h₂ : P < A)
    (h₃ : 1 + A < 2 * (1 + P)) (hs : a * P = A * B) (ha : 0 < b) (hl : b ≤ a) :
    2 / (1 + A) - 1 / (1 + P) ≤ 2 / (1 + b) - 1 / (1 + B) := by
  have h₀ : 0 < a := ha.trans_le hl
  have hh : 0 < A := hp.trans h₂
  have h₄ : (P-B)*(1+a) ≤ (A-a)*(1+B) := by
    apply le_of_mul_le_mul_right _ hp
    have hs' : (A-a)*P = A*(P-B) := by rw [sub_mul,hs]; ring
    rw [mul_right_comm,mul_right_comm (A-a),hs']
    have h₅ : P*(1+a) ≤ A*(1+B) := by linarith only [h₂,hs]
    linarith only [mul_nonneg (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr h₅)]
  have h₅ := mul_le_mul h₃.le h₄ (by have := sub_pos.mpr h₁; positivity) (by positivity)
  have h₆ : 2/(1+A)-1/(1+P) ≤ 2/(1+a)-1/(1+B) := by
    field_simp
    linarith only [h₅]
  exact h₆.trans (by gcongr)

end
end SPR.N8.Fourth
