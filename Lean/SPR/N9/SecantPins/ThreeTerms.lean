import SPR.N9.SecantPins.Third

/-!
# Use the same residual slope once for the two terminal factors
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def increment := stride C * (slack C-2*price C)

def thirdA := grow C C.ρ C.γ + increment C
def thirdB := grow C C.π C.γ + stride C * (slack C/2)
def thirdTail := fall C C.y C.γ + 2*fall C C.δ C.γ + increment C
def thirdCap := thirdA C * thirdB C * ((thirdTail C)^2 / 8)

theorem remainder :
    (grow C C.a C.γ - grow C C.ρ C.γ) +
      2*(grow C C.b C.γ-grow C C.π C.γ-stride C*price C) +
      (fall C C.p C.γ - fall C C.y C.γ) +
      2*(fall C C.q C.γ - fall C C.δ C.γ) < increment C := by
  have h : reserve C < slack C := by
    rw [slack,lt_div_iff₀ C.zero_v]
    linarith only [sharper C]
  have he := mul_lt_mul_of_pos_left h (stride_pos C)
  unfold reserve stride at he
  unfold increment grow fall stride
  linarith only [he]

theorem parts :
    grow C C.a C.γ < thirdA C ∧ grow C C.b C.γ < thirdB C ∧
      fall C C.p C.γ+2*fall C C.q C.γ < thirdTail C := by
  have ha := mul_lt_mul_of_pos_left (lt_left (ρa C) (av C)) (stride_pos C)
  have hb := mul_lt_mul_of_pos_left (charge C) (stride_pos C)
  have hp := mul_lt_mul_of_pos_left (pP C) (stride_pos C)
  have hq := mul_lt_mul_of_pos_left (qQ C) (stride_pos C)
  have he := remainder C
  unfold eB B B₀ at hb
  unfold P P₀ at hp
  unfold TwoPrices.Band.Q Q₀ at hq
  unfold thirdA thirdB thirdTail
  simp only [increment,grow,fall,stride] at ha hb hp hq he ⊢
  constructor
  · linarith only [he,hb,hp,hq]
  constructor
  · linarith only [he,ha,hp,hq]
  linarith only [he,ha,hb]

theorem third_limit : 0 < fac C C.γ ∧ fac C C.γ < thirdCap C := by
  have ha := growing C (av C) C.vγ
  have hb := growing C (bv C) C.vγ
  have hp := falling C ((γy C).trans (yp C)) C.vγ
  have hq := falling C ((γy C).trans (yδ C) |>.trans C.δq) C.vγ
  obtain ⟨h₁,h₂,h₃⟩ := parts C
  have hw := pow_le_pow_left₀ (add_pos hp (mul_pos two_pos hq)).le h₃.le 2
  have he : fall C C.p C.γ * fall C C.q C.γ ≤ (thirdTail C)^2/8 := by
    linarith only [hw,sq_nonneg (fall C C.p C.γ-2*fall C C.q C.γ)]
  rw [fac,mul_assoc (grow C C.a C.γ * grow C C.b C.γ)]
  exact ⟨mul_pos (mul_pos ha hb) (mul_pos hp hq),
    (mul_lt_mul_of_pos_right ((mul_lt_mul_of_pos_right h₁ hb).trans
      (mul_lt_mul_of_pos_left h₂ (ha.trans h₁))) (mul_pos hp hq)).trans_le
      (mul_le_mul_of_nonneg_left he (mul_pos (ha.trans h₁) (hb.trans h₂)).le)⟩

theorem third :
    thirdDemand C * thirdLoad C < pressure C * (thirdCap C)^2 :=
  (third_floor C).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (third_limit C).1.le (third_limit C).2.le 2) (press_pos C).le)

end
end SPR.N9.SecantPins
