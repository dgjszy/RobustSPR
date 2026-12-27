import SPR.N8.QuarticCost.Check

/-!
# Affine interpolation between the two checks in ζ
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

set_option maxHeartbeats 1400000 in
-- The six expressions depend affinely on z, even on the second maximum branch.
theorem interpolate {a J M O z l r f k : ℝ} (w : ℝ)
    (hl : l ≤ z) (hr : z ≤ r)
    (h₀ : Check a J M O l f k (1 + w * l)) (h₁ : Check a J M O r f k (1 + w * r)) :
    Check a J M O z f k (1 + w * z) := by
  rcases hl.eq_or_lt with h|ha'
  · subst l; exact h₀
  rcases hr.eq_or_lt with h|hb'
  · subst r; exact h₁
  obtain ⟨l0,l1,l2,l3,l4,l5⟩ := h₀
  obtain ⟨r0,r1,r2,r3,r4,r5⟩ := h₁
  dsimp only [Check,Fp,Fc,Fs,S,F] at *
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals apply pos_of_mul_pos_right _ (sub_pos.mpr (ha'.trans hb')).le
  · linarith only [mul_pos (sub_pos.mpr hb') l0,mul_pos (sub_pos.mpr ha') r0]
  · linarith only [mul_pos (sub_pos.mpr hb') l1,mul_pos (sub_pos.mpr ha') r1]
  · linarith only [mul_pos (sub_pos.mpr hb') l2,mul_pos (sub_pos.mpr ha') r2]
  · linarith only [mul_pos (sub_pos.mpr hb') l3,mul_pos (sub_pos.mpr ha') r3]
  · linarith only [mul_pos (sub_pos.mpr hb') l4,mul_pos (sub_pos.mpr ha') r4]
  · linarith only [mul_pos (sub_pos.mpr hb') l5,mul_pos (sub_pos.mpr ha') r5]

end
end SPR.N8.QuarticCost
