import SPR.N9.TwoPrices.Quadratic

/-!
# Pay four fifths and three halves of the two excess reciprocals
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

theorem anchored {z b a B R : ℝ} (hr : 0 ≤ R) (h : 5 * z ^ 2 + 2 * b ^ 2 ≤ R ^ 2)
    (hz : z ≤ a) (hb : b ≤ B) (hab : a ≤ B) :
    R^2 + 2*(a^2-z^2) + 2*(B^2-b^2) ≤ (R+4/5*(a-z)+3/2*(B-b))^2 := by
  obtain ⟨h₁,h₂⟩ := planes hr h
  have ha := sub_nonneg.mpr hz
  have hB := sub_nonneg.mpr hb
  linarith only [mul_le_mul_of_nonneg_right h₁ ha,mul_le_mul_of_nonneg_right h₂ hB,
    mul_le_mul_of_nonneg_right hab ha,mul_nonneg ha hB,sq_nonneg (B-b)]

theorem tight {z b a B p q P Q c R : ℝ} (hr : 0 ≤ R)
    (h : 5 * z ^ 2 + 2 * b ^ 2 + p ^ 2 + 2 * q ^ 2 ≤ R ^ 2)
    (hz : z ≤ a) (hb : b ≤ B) (hab : a ≤ B)
    (hp : 0 < P) (hp' : P ≤ p) (hq : 0 < Q) (hq' : Q ≤ q)
    (hc : c ^ 2 ≤ 2 * a ^ 2 + 2 * B ^ 2 + P ^ 2 + 2 * Q ^ 2 + 3 * z ^ 2) :
    c ≤ R + 4/5*(a-z) + 3/2*(B-b) := by
  have he := anchored hr (show 5*z^2+2*b^2 ≤ R^2 by
    linarith only [h,sq_nonneg p,sq_nonneg q]) hz hb hab
  have ha := sub_nonneg.mpr hz
  have hB := sub_nonneg.mpr hb
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h,he,hc,pow_le_pow_left₀ hp.le hp' 2,pow_le_pow_left₀ hq.le hq' 2]

end
end SPR.N9.TwoPrices
