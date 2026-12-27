import Mathlib.Tactic

/-!
# Upper comparison on one actual secant without an intermediate node
-/

namespace SPR.N9.Beam

noncomputable section


variable {S U X C F T J : ℝ}

def term (S X C t M : ℝ) := (t - X) * (t - C) / (t - S) * M

theorem weighted_id (hs : S < U) (hu : U < 1)
    (hj : (1 - U) * J = (1 - C) * F - (U - C) * T) :
    (1 - S) * (U - S) * (term S X C 1 F - term S X C U T) =
      (1 - U) * (((1 - S) * (U - S) - (S - X) * (S - C)) * J - (S - X) * (1 - C) * (F - J)) := by
  have h₁ := sub_pos.mpr (hs.trans hu)
  have h₂ := sub_pos.mpr hs
  have ha : (1 - S) * term S X C 1 F = (1 - X) * (1 - C) * F := by
    rw [term,← mul_assoc,mul_div_cancel₀ _ h₁.ne']
  have hb : (U - S) * term S X C U T = (U - X) * (U - C) * T := by
    rw [term,← mul_assoc,mul_div_cancel₀ _ h₂.ne']
  linear_combination (U - S) * ha - (1 - S) * hb - (1 - S) * (U - X) * hj

theorem charge_upper (hs : S < U) (hu : U < 1) (hx : X < S) (hc : C < S)
    (ht : 0 < T) (hf : J < F) (hj : (1 - U) * J = (1 - C) * F - (U - C) * T)
    (h : term S X C U T < term S X C 1 F) :
    0 < J ∧ term S X C 1 F - term S X C U T <
      (1 - U) * J * (1 - (S - X) * (S - C) / (1 - S) ^ 2) := by
  have h₁ := sub_pos.mpr (hs.trans hu)
  have h₂ := sub_pos.mpr hs
  have h₃ := sub_pos.mpr hu
  have h₄ := sub_pos.mpr hx
  have h₅ := sub_pos.mpr hc
  have h₆ := sub_pos.mpr (hx.trans hs)
  have h₇ := sub_pos.mpr (hc.trans hs)
  have hp : 0 < J := by
    apply pos_of_mul_pos_right _ h₃.le
    rw [hj]
    rw [term,term] at h
    apply pos_of_mul_pos_right _ (mul_pos h₂ (sub_pos.mpr (hx.trans (hs.trans hu)))).le
    have he := (div_lt_div_iff₀ h₂ h₁).mp
      (show (U - X) * (U - C) * T / (U - S) < (1 - X) * (1 - C) * F / (1 - S) by
        rw [mul_div_right_comm,mul_div_right_comm _ F]; exact h)
    linarith only [he,mul_pos (mul_pos h₃ h₄) (mul_pos h₇ ht)]
  refine ⟨hp,?_⟩
  have hm := mul_pos (mul_pos h₃ h₄)
    (mul_pos (sub_pos.mpr (hc.trans (hs.trans hu))) (sub_pos.mpr hf))
  have ha := mul_pos h₁ h₂
  have hb : (S - X) * (S - C) / (1 - S) ^ 2 ≤ (S - X) * (S - C) / ((1 - S) * (U - S)) := by
    rw [sq]
    exact div_le_div_of_nonneg_left (mul_pos h₄ h₅).le ha
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.le _) h₁.le)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) (mul_pos h₃ hp).le)
  apply lt_of_mul_lt_mul_left _ ha.le
  rw [weighted_id hs hu hj,mul_left_comm _ ((1 - U) * J),mul_sub ((1 - S) * (U - S)) 1,mul_one,
    mul_div_cancel₀ _ ha.ne']
  linarith only [hm]

end
end SPR.N9.Beam

