import SPR.N8.Envelope.Surplus

/-!
# The lower bound for the early root gap
-/

namespace SPR.N8.Envelope

noncomputable section

namespace Scene.Valid

variable {S : Scene} (h : S.Valid)

include h

def H₀ (S : Scene) := (4 * S.n * (1 - S.z) - S.c ^ 2) / (4 * S.n + S.c)

theorem product : S.debt < S.J * S.c := by
  have hh : S.δ - S.Y < S.c := by rw [dc S]; linarith only [h.oy]
  exact h.costLimit.trans_lt (mul_lt_mul_of_pos_left hh h.jp)

/-- Keep γ in the square estimate and raise it to n only at the end. -/
theorem smallI : 4 * S.γ * (S.i - (S.γ - S.Y)) < S.c * (S.c + S.H) := by
  have hg := zero_lt_one.trans h.og
  have hr := mul_pos h.cp (add_pos h.cp h.hp)
  rcases le_or_gt S.i S.B with hi|hi
  · have he := h.jp
    unfold J at he
    linarith only [mul_pos hg (sub_pos.mpr (hi.trans_lt (sub_pos.mp he))), hr]
  have ht := sub_pos.mpr hi
  have hs : (S.i - S.B) ^ 2 < S.T := by
    rw [sq]
    exact (mul_lt_mul_of_pos_right h.alpha ht).trans h.loss
  have h₁ := mul_lt_mul_of_pos hs (lt_add_of_pos_right S.γ h.ap)
    (sq_pos_of_pos ht) (add_pos hg h.ap)
  have h₂ := (h₁.trans h.debtCost).trans
    (mul_lt_mul_of_pos_right h.product (sub_pos.mpr (h.ineq.trans h.nd)))
  have h₃ : S.δ - S.i = S.c + S.H := by rw [dc S, i]; ring
  rw [h₃] at h₂
  apply lt_of_mul_lt_mul_left _ h.jp.le
  have he := mul_nonneg hg.le (sq_nonneg (S.i - S.B - 2 * S.J))
  unfold J at he h₂ ⊢
  linarith only [he, h₂]

theorem earlyFloor (hc : S.c < 1) : H₀ S ≤ S.H := by
  have hg := zero_lt_one.trans h.og
  have h₁ : S.c * (S.c + S.H) < 4 * S.γ * S.n := by
    have ha := mul_lt_of_lt_one_left (add_pos h.cp h.hp) hc
    have hb := h.og.trans_le (le_mul_of_one_le_right hg.le h.no.le)
    linarith only [ha, hb, h.ht, hc]
  have h₂ := mul_pos (sub_pos.mpr h.gn) (sub_pos.mpr h₁)
  have h₃ := mul_lt_mul_of_pos_left h.smallI h.np
  have h₄ := mul_pos (mul_pos h.np hg) (sub_pos.mpr h.oy)
  have hn := h.np
  have hp := h.cp
  rw [H₀, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hg
  unfold i at h₃
  unfold n at h₂ h₃ h₄ ⊢
  linarith only [h₂, h₃, h₄]

theorem floorZ : S.z + H₀ S ≤ 1 := by
  have hn := h.np
  have hc := h.cp
  rw [H₀, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  have hx : 0 < S.c * (1 + S.D) := mul_pos hc (add_pos zero_lt_one h.dp)
  unfold c at hx ⊢
  linarith only [hx]

end Scene.Valid

end
end SPR.N8.Envelope
