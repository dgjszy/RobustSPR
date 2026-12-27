import SPR.N8.Envelope.Scene

/-!
# A common lower estimate at the middle odd contact
-/

namespace SPR.N8.Envelope

noncomputable section

namespace Scene.Valid

variable {S : Scene} (h : S.Valid)

include h

/-- Evaluate the affine bound at the largest permitted displacement. -/
def f (S : Scene) (k : ℝ) :=
  (S.n * (S.n - S.i + k) + (k - S.i)) / (S.n - S.i + k + (k - S.i) * (S.n - S.i))

theorem ratioX :
    (S.n + S.r / (S.n - S.i)) / (1 + S.r) < S.n * S.bx := by
  have hn := h.np
  have hp := sub_pos.mpr h.ineq
  have hr := h.rp
  have he : S.n + S.r / (S.n - S.i) < S.n * S.ratio :=
    (add_lt_add_right (div_lt_div_of_pos_right (lt_mul_of_one_lt_left hr h.ok) hp) _).trans h.price
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h.x hn.le)
  rw [← mul_div_assoc]
  exact div_lt_div_of_pos_right he (add_pos zero_lt_one hr)

theorem casesX : S.n < S.n * S.bx ∨ f S S.k < S.n * S.bx := by
  have hp := sub_pos.mpr h.ineq
  have hr := h.rp
  have hk := h.kp
  have hi := sub_pos.mpr (h.io.trans h.ok)
  have hh := h.ratioX
  rcases le_total (S.n * (S.n - S.i)) 1 with he|he
  · left
    refine lt_of_le_of_lt ?_ hh
    field_simp
    linarith only [mul_le_mul_of_nonneg_right he hr.le]
  · right
    refine lt_of_le_of_lt ?_ hh
    unfold f
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_pos.mpr h.width).le]

theorem denBound :
    S.H * S.n * (S.n + 1) < (S.n - S.i + 1 + (1 - S.i) * (S.n - S.i)) *
      (S.n - S.i + S.k + (S.k - S.i) * (S.n - S.i)) := by
  have ha : S.n + S.H < S.n - S.i + 1 + (1 - S.i) * (S.n - S.i) := by
    have he := mul_pos (sub_pos.mpr h.io) (sub_pos.mpr h.ineq)
    unfold i at he ⊢
    linarith only [he]
  have hb : S.n + S.H < S.n - S.i + S.k + (S.k - S.i) * (S.n - S.i) := by
    have he := mul_pos (sub_pos.mpr (h.io.trans h.ok)) (sub_pos.mpr h.ineq)
    unfold i at he ⊢
    linarith only [he, h.ok]
  have hp := add_pos h.np h.hp
  refine lt_trans ?_ (mul_lt_mul_of_pos ha hb hp (hp.trans hb))
  linarith only [mul_pos (sub_pos.mpr h.ht) (sq_pos_of_pos h.np),
    mul_pos h.hp h.np, sq_nonneg S.H]

theorem fLoss : S.H * (f S 1 - f S S.k) < S.z * (S.k - 1) := by
  have hp := sub_pos.mpr h.ineq
  have hk := h.kp
  have hi := sub_pos.mpr (h.io.trans h.ok)
  have hj := sub_pos.mpr h.io
  have hn := h.np
  have h₁ : S.n * (S.n - S.i) - 1 ≤ S.z * (S.n + 1) := by
    have he := mul_pos hn h.ip
    unfold n at he ⊢
    linarith only [he]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_pos h.hp hn).le
  have h₃ := mul_lt_mul_of_pos_left h.denBound h.zp
  unfold f
  field_simp
  linarith only [mul_lt_mul_of_pos_right h₃ (sub_pos.mpr h.ok),
    mul_le_mul_of_nonneg_right h₂ (sub_pos.mpr h.ok).le]

theorem fOne : S.b₀ ≤ f S 1 := by
  have hp := sub_pos.mpr h.ineq
  have ho := sub_pos.mpr h.io
  have hn := h.np
  have hz := h.zp
  have hh := h.hp
  have he := mul_pos (sub_pos.mpr h.ht) (show 0 <
    S.H * (S.z ^ 2 + 3 * S.z + 3) + S.z * (S.z + 1) * (S.z + 2) by positivity)
  unfold b₀ f
  field_simp
  unfold n i
  linarith only [he]

theorem bPos : 0 < S.b₀ := by
  have hn := h.np
  unfold b₀
  positivity

theorem bLess : S.b₀ < S.n := by
  have hn := h.np
  unfold b₀
  field_simp
  linarith only [mul_pos (sub_pos.mpr h.no) (add_pos hn zero_lt_one)]

theorem middle : S.m * S.b₀ < S.z * (S.k - 1) + S.H * (S.n * S.bx) := by
  have hm := mul_lt_mul_of_pos_right h.mh h.bPos
  rcases h.casesX with he|he
  · have ha := mul_lt_mul_of_pos_left (h.bLess.trans he) h.hp
    linarith only [hm, ha, mul_pos h.zp (sub_pos.mpr h.ok)]
  · have ha := mul_lt_mul_of_pos_left he h.hp
    linarith only [hm, ha, h.fLoss, mul_le_mul_of_nonneg_left h.fOne h.hp.le]

end Scene.Valid

end
end SPR.N8.Envelope
