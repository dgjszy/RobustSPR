import SPR.N9.SecantPins.Combined

/-!
# The third true root requires a positive payment for the first terminal pin
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def thirdQ := fall C C.δ C.γ + increment C / 2
def multiplier := thirdA C * thirdB C * thirdQ C
def lowerP := Real.sqrt (thirdDemand C * thirdLoad C / (pressure C * multiplier C^2))
def payP := max 0 ((lowerP C - fall C C.y C.γ) / stride C)

theorem p_pos : 0 < fall C C.p C.γ := falling C ((γy C).trans (yp C)) C.vγ
theorem q_pos : 0 < fall C C.q C.γ :=
  falling C ((γy C).trans ((yδ C).trans C.δq)) C.vγ

theorem upperQ : fall C C.q C.γ < thirdQ C := by
  have hp : fall C C.y C.γ < fall C C.p C.γ :=
    sub_lt_sub_left (mul_lt_mul_of_pos_left (pP C) (stride_pos C)) _
  have he := (parts C).2.2
  unfold thirdTail at he
  unfold thirdQ
  linarith only [hp,he]

theorem split_bound :
    fac C C.γ < multiplier C * fall C C.p C.γ := by
  obtain ⟨h₁,h₂,_⟩ := parts C
  have ha := (growing C (av C) C.vγ).trans h₁
  have hb := growing C (bv C) C.vγ
  have hh := (mul_lt_mul_of_pos_right h₁ hb).trans (mul_lt_mul_of_pos_left h₂ ha)
  have h := (mul_lt_mul_of_pos_right hh (q_pos C)).trans
    (mul_lt_mul_of_pos_left (upperQ C) (mul_pos ha (hb.trans h₂)))
  unfold fac multiplier
  rw [mul_right_comm _ (fall C C.p C.γ)]
  exact mul_lt_mul_of_pos_right h (p_pos C)

theorem p_floor : lowerP C < fall C C.p C.γ := by
  have ha := (third_limit C).1
  have h := ha.trans (split_bound C)
  have hm := pos_of_mul_pos_left h (p_pos C).le
  have hp := mul_pos (press_pos C) (sq_pos_of_pos hm)
  have he := (third_floor C).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ha.le (split_bound C).le 2) (press_pos C).le)
  rw [mul_pow,← mul_assoc] at he
  exact Real.sqrt_lt' (p_pos C) |>.mpr ((div_lt_iff₀ hp).mpr
    (he.trans_eq (mul_comm _ _)))

theorem paidP : payP C < eP C := by
  refine max_lt (pos_p C) ((div_lt_iff₀ (stride_pos C)).mpr ?_)
  have h := p_floor C
  unfold eP P P₀ stride
  unfold fall at h ⊢
  linarith only [h]

end
end SPR.N9.SecantPins
