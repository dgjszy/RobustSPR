import SPR.N8.Reverse567.Remove
import SPR.N8.Reverse567.Charts

/-!
# Both strips with C below one
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Front

variable {A : Front} (H : A.Valid)

theorem pol (A : Front) : 1 - A.w * A.C = A.e := by linarith only [A.cw,A.er]
theorem Lw (A : Front) : A.t + A.C * A.w = A.L := by linarith only [A.tr,A.cw]

include H

theorem Valid.low (hc : A.C < 1) (ht : A.t ≤ 1) : False := by
  have h₁ : 0 ≤ shortLow A.t A.C A.w := signShortLow H.tpos ht A.cp hc A.wp A.w1
  dsimp only [shortLow] at h₁
  rw [← A.tt,← A.bc,← A.factorQ,A.pol] at h₁
  have h₂ := H.rate (div_pos A.tp (by norm_num : (0:ℝ) < 4)) (by linarith only [H.tStrip ht])
  have he : A.e*A.Q*A.T < A.B^2*A.μ*A.w := by linarith only [h₂]
  have hp := sub_pos.mpr A.w1
  linarith only [h₁,mul_lt_mul_of_pos_right H.shortZ (mul_pos (mul_pos A.bp A.wp) hp),
    mul_lt_mul_of_pos_right he (mul_pos hp (add_pos A.bp zero_lt_one))]

set_option maxHeartbeats 500000 in
-- Combining the three normalized inequalities expands products of degree seven.
/-- In the second strip keep both upper bounds on μ with weights 5 and 4. -/
theorem Valid.high (hc : A.C < 1) (ht : 1 ≤ A.t) : False := by
  have h₁ := signShortHigh ht H.ltFour A.cp hc A.wp A.w1
  dsimp only [shortHigh] at h₁
  rw [← A.tt,← A.bc,← A.factorQ,A.pol,A.Lw,← A.sr] at h₁
  have h₂ := H.rate (div_pos A.lp A.sp) (by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ A.sp]
    exact H.lStrip)
  rw [← mul_div_assoc,div_lt_iff₀ A.sp] at h₂
  have h₃ := H.b (by linarith only [A.tr,A.pp,ht])
  have hp := sub_pos.mpr A.w1
  have ha := add_pos A.bp zero_lt_one
  have hz := mul_lt_mul_of_pos_right H.shortZ
    (mul_pos (mul_pos (mul_pos A.bp A.wp) (mul_pos H.tpos A.sp)) hp)
  have hm := mul_lt_mul_of_pos_right h₂ (mul_pos (mul_pos H.tpos ha) hp)
  have hb := mul_lt_mul_of_pos_right h₃
    (mul_pos (mul_pos (sq_pos_of_pos A.bp) ha) (mul_pos A.wp hp))
  linarith only [h₁,hz,hm,hb]

theorem Valid.long : 1 ≤ A.C := by
  by_contra! hc
  rcases le_total A.t 1 with ht|ht
  · exact H.low hc ht
  · exact H.high hc ht

end Front

end
end SPR.N8.Reverse567
