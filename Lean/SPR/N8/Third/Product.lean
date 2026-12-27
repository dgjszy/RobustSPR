import Mathlib.Tactic

/-!
# A first-order product contradiction at the early pair

The interpolation obstruction orders two products of reciprocal gaps.
Only a single derivative at the first cut is needed: the width at the
second cut is at least the value of its tangent. No second derivative
of a rational function or sign of an unobserved contact is used.
-/

namespace SPR.N8.Third

noncomputable section

private theorem principal {U V Z : ℝ}
    (hu : 0 < U) (hv : V < U) (hu' : U < 1) (hz : 0 < Z) (hz' : Z < 1) :
    (1+U+U*V+2*Z)*(1-U)*(1-Z)^2 < 1 := by
  have hm : (1+U+U*V+2*Z)*(1-U) < 1+2*Z := by
    have h₁ := mul_lt_mul_of_pos_left hv (mul_pos hu (sub_pos.mpr hu'))
    linarith only [h₁,pow_pos hu 3,mul_pos hu hz]
  have hn : (1+2*Z)*(1-Z)^2 ≤ 1 := by
    linarith only [mul_pos (sq_pos_of_pos hz) (show 0 < 3-2*Z by linarith)]
  exact (mul_lt_mul_of_pos_right hm (sq_pos_of_pos (sub_pos.mpr hz'))).trans_le hn

/-- Bound the complete ratio by the normalized tangent 1 + R. -/
theorem product {U V Z A B C q R : ℝ} (hu : 0 < U) (hu' : U < 1)
    (hv : 0 < V) (hvu : V < U) (hz : 0 < Z) (hz' : Z < 1)
    (ha : 0 < A) (hb : B < V) (hc : 0 < C)
    (h : (1 - U) * (1 - V) < (1 - A) * (1 - C)) (hr : 0 ≤ R)
    (he : q = 2 * (U + V + Z) - A - B - C + R) :
    (1+q)*((1-U)*(1-V))^2*(1-Z)^2 < (1+R)*((1-A)*(1-B)*(1-C)) := by
  let L := (1-U)*(1-V)
  let P := (1-A)*(1-C)
  have h₁ := sub_pos.mpr hu'
  have h₂ := sub_pos.mpr (hvu.trans hu')
  have h₃ := sub_pos.mpr hz'
  have h₄ := sub_pos.mpr (hb.trans (hvu.trans hu'))
  have hl : 0 < L := mul_pos h₁ h₂
  have hp : 0 < P := hl.trans h
  have h₅ : (1+q-R)*L ≤ P*(L+2*U+2*V+2*Z-B) := by
    have hh : 0 < 2*U+2*V+2*Z-B := by linarith
    have h₆ := mul_le_mul_of_nonneg_right h.le hh.le
    have h₇ : 1+q-R ≤ P+(2*U+2*V+2*Z-B) := by
      unfold P
      linarith only [he,mul_pos ha hc]
    linarith only [h₆,mul_le_mul_of_nonneg_right h₇ hl.le]
  have h₆ : (L+2*U+2*V+2*Z-B)*(1-V) ≤ (1+U+U*V+2*Z)*(1-B) := by
    unfold L
    linarith only [mul_pos (sub_pos.mpr hb) (show 0 < U+V+U*V+2*Z by positivity)]
  have h₇ : (1+q-R)*L^2*(1-Z)^2 < P*(1-B) := by
    have h₈ := mul_le_mul_of_nonneg_right h₅ (mul_pos hl (sq_pos_of_pos h₃)).le
    have h₉ := mul_le_mul_of_nonneg_left h₆
      (mul_pos (mul_pos hp h₁) (sq_pos_of_pos h₃)).le
    have h₁₀ := mul_lt_mul_of_pos_right (principal hu hvu hu' hz hz') (mul_pos hp h₄)
    dsimp only [L] at h₈ h₉ ⊢
    linarith only [h₈,h₉,h₁₀]
  have h₈ : L*(1-Z)^2 ≤ 1-B := by
    have h₉ : L ≤ 1-V := mul_le_of_le_one_left h₂.le (by linarith)
    exact (mul_le_of_le_one_right hl.le (pow_le_one₀ h₃.le (by linarith))).trans
      (h₉.trans (by linarith))
  have h₉ : L^2*(1-Z)^2 ≤ P*(1-B) := by
    rw [sq L,mul_assoc]
    exact mul_le_mul h.le h₈ (by positivity) hp.le
  have h₁₀ := mul_le_mul_of_nonneg_left h₉ hr
  dsimp only [L,P] at h₇ h₁₀
  linarith only [h₇,h₁₀]

end
end SPR.N8.Third
