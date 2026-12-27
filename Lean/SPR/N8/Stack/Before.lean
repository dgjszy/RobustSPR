import SPR.N8.Stack.Convex

/-!
# The two early tangent inequalities from a descending late chord
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Twin Middle

variable {A B : Pair} {a b r x y : ℝ}

/-- Two low centres force strict decrease at both earlier positions. -/
theorem low (hr : 0 ≤ r) (ha : r < a) (hab : a < b) (hx : b < x) (hy : x < y)
    (hm : A.m ≤ b) (hn : B.m ≤ b) (hd : quotient A B r y < quotient A B r x)
    (hp : 0 < A.val a) (hq : 0 < A.val b) (hp' : 0 < B.val a) (hq' : 0 < B.val b) :
    quotient A B r b < quotient A B r a ∧ 0 < lose A B r a ∧ 0 < lose A B r b ∧
      lose A B r b - lose A B r a ≤ (b - a) * (lose A B r a * lose A B r b) := by
  have hb := ha.trans hab
  have he := hb.trans hx
  have hl := mass hr he hy (hn.trans hx.le) hd
  have hu : quotient B A r y < quotient B A r x := by simpa [quotient,mul_comm] using hd
  have hh := mass hr he hy (hm.trans hx.le) hu
  have hf : (b-r)^2 ≤ (x-r)*(y-r) := by
    rw [sq]
    exact mul_le_mul (sub_le_sub_right hx.le _) (sub_le_sub_right (hx.trans hy).le _)
      (sub_pos.mpr hb).le (sub_pos.mpr he).le
  have ht : (b-r)^4 ≤ A.val r*B.val r := by
    rw [show (b-r)^4 = (b-r)^2*(b-r)^2 by ring]
    exact mul_le_mul (hf.trans hl.le) (hf.trans hh.le) (sq_nonneg _) (A.nn hr)
  obtain ⟨h₁,h₂,h₃⟩ := slope_order ha hab hx hy hm hn ht
  have hz := sub_neg.mpr hd
  rw [secant _ _ he (he.trans hy)] at hz
  have hv := h₃.trans_lt (neg_of_mul_neg_right hz (sub_pos.mpr hy).le)
  have hw := h₂.trans_lt hv
  have hz₁ : 0 < quotient A B r a := div_pos (mul_pos hp hp') (sub_pos.mpr ha)
  have hz₂ : 0 < quotient A B r b := div_pos (mul_pos hq hq') (sub_pos.mpr hb)
  rw [diagonal _ _ ha hp hp',diagonal _ _ hb hq hq']
  refine ⟨sub_neg.mp ((secant _ _ ha hb).trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hab) hw)),
    div_pos (neg_pos.mpr (h₁.trans_lt hw)) hz₁,div_pos (neg_pos.mpr hv) hz₂,
    logarithmic hz₁ hz₂ (neg_pos.mpr hv) (sub_pos.mpr hab) (neg_le_neg h₂) (neg_le_neg h₁) ?_⟩
  linarith only [secant A B ha hb]

end
end SPR.N8.Stack
