import SPR.N9.Quintic.Remove

/-!
# The correction can only strengthen the two chord tests

On either side of c we need monotonicity of d²/(d+k) as a function
of the nonnegative distance d. This also covers a zero leading term.
-/

namespace SPR.N9.Quintic

open Polynomial SPR.N8.Head

noncomputable section

variable {p : ℝ[X]} {r a b c x y g j q W A : ℝ}

private theorem monotone {s t k : ℝ} (hs : 0 < s) (ht : s < t) (hk : 0 < k) :
    s^2 / (s+k) ≤ t^2 / (t+k) := by
  have hp := hs.trans ht
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr ht) (show 0 < s*t+k*(t+s) by positivity)]

theorem cost_nn (hr : 0 ≤ r) (ha : r < a) (hj : a < j) (hq : 0 ≤ q) (hw : 0 ≤ W) :
    0 ≤ cost r c j q W a := by
  have := sub_pos.mpr ha
  have := sub_pos.mpr hj
  unfold cost
  positivity

theorem early (hr : 0 ≤ r) (ha : r < a) (hab : a < b) (hc : b < c)
    (hj : c < j) (hq : 0 ≤ q) (hw : 0 ≤ W) :
    cost r c j q W b ≤ cost r c j q W a := by
  have h₁ := sub_pos.mpr hc
  have h₂ := sub_lt_sub_left hab c
  have h₃ := sub_pos.mpr ha
  have h₄ := monotone h₁ h₂ (sub_pos.mpr hj)
  rw [show c-b+(j-c) = j-b by ring,show c-a+(j-c) = j-a by ring] at h₄
  rw [cost,cost,← neg_sub c b,← neg_sub c a,neg_sq,neg_sq]
  apply add_le_add _ (mul_le_mul_of_nonneg_left h₄ hw)
  gcongr

theorem late (hr : 0 ≤ r) (hc : r < c) (hx : c < x) (hxy : x < y)
    (hj : y < j) (hq : 0 ≤ q) (hw : 0 ≤ W) :
    cost r c j q W x ≤ cost r c j q W y := by
  have h₁ := sub_pos.mpr hx
  have h₂ := sub_lt_sub_right hxy c
  have h₃ := sub_pos.mpr hj
  have h₄ := monotone h₁ h₂ (sub_pos.mpr hc)
  rw [show x-c+(c-r) = x-r by ring,show y-c+(c-r) = y-r by ring] at h₄
  unfold cost
  apply add_le_add
  · exact add_le_add (by gcongr) (mul_le_mul_of_nonneg_left h₄ (mul_nonneg hq hr))
  gcongr

end
end SPR.N9.Quintic

