import SPR.N8.Envelope.Odd

/-!
# The basic slope and a short - distance alternative
-/

namespace SPR.N8.Envelope

noncomputable section

namespace Scene.Valid

variable {S : Scene} (h : S.Valid)

include h

/-- Any lower bound on the middle gain gives an unscaled x price. -/
theorem xEstimate {y : ℝ} (hy : S.m * y ≤ S.z * (S.k - 1) + S.H * (S.n * S.bx)) :
    1 + S.m * (y * S.c / (S.z * S.δ)) < S.Xprice := by
  have ht : 0 < S.δ + S.Ω := add_pos h.δp h.omegaP
  have hf : S.c / S.δ < (S.c + S.Ω) / (S.δ + S.Ω) := by
    rw [div_lt_div_iff₀ h.δp ht]
    have he : S.δ = S.c + 1 := by unfold c δ n; ring
    rw [he]
    linarith only [h.omegaP]
  have hh : S.c / S.δ < 1 := by
    rw [div_lt_one h.δp]
    unfold c δ n
    linarith
  have hk := sub_pos.mpr h.ok
  have hp := h.hp
  have hn := h.np
  have hz := h.zp
  have hb := h.bxPos
  have hc := h.cp
  have hd := h.δp
  have h₁ : 1 + (S.k - 1) * (S.c / S.δ) < S.Y := by
    linarith only [mul_lt_mul_of_pos_left hh hk, h.ky]
  have h₂ : S.H < (S.Y - 1) * (S.H / (S.k - 1)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hk]
    linarith only [mul_pos (sub_pos.mpr h.ky) hp]
  have h₃ := mul_lt_mul_of_pos (mul_lt_mul_of_pos_right h₂ hb) hf (mul_pos hp hb)
    (div_pos (add_pos hc h.omegaP) ht)
  have h₄ := mul_lt_mul_of_pos_right h₃ (div_pos hn hz)
  have h₅ := lt_mul_of_one_lt_right (lt_trans (by positivity) h₄) (lt_add_of_pos_right 1 h.ep)
  refine lt_of_le_of_lt ?_ (add_lt_add h₁ (h₄.trans h₅))
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hy hc.le]

theorem basicSlope : 1 + S.m * S.X < S.Xprice := h.xEstimate h.middle.le

theorem scaledSlope : 1 + S.m * S.X < S.Xprice / S.V := by
  have hm := h.mp
  have hx : 0 < S.X := div_pos (mul_pos h.bPos h.cp) (mul_pos h.zp h.δp)
  rw [lt_div_iff₀ h.vp]
  exact (mul_lt_of_lt_one_right (by positivity) h.oneV).trans h.basicSlope

theorem ratioCases :
    S.n < S.n * S.bx ∨ S.δ / (1 + S.D * (S.z + S.H)) < S.n * S.bx := by
  have hp := sub_pos.mpr h.ineq
  have hr := h.rp
  have hs : S.r < S.D * (S.n - S.i) :=
    (lt_mul_of_one_lt_right hr h.ok).trans h.short
  have he : S.z + S.H = S.n - S.i := by unfold n i; ring
  have hd := h.dp
  rcases le_total (S.n * (S.n - S.i)) 1 with hh|hh
  · refine Or.inl (lt_of_le_of_lt ?_ h.ratioX)
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hh hr.le]
  · refine Or.inr (lt_of_le_of_lt ?_ h.ratioX)
    rw [he, δ]
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_pos.mpr hs).le]

/-- Retain the gain and the surplus in the same lower bound. -/
theorem extra {b : ℝ} (_hb : 0 < b) (he : S.δ * b ≤ S.n * S.bx) :
    1 + S.H * b / S.z * S.Tstar * (S.c + S.Ω) * (1 + S.ε) < S.Xprice := by
  have hz := h.zp
  have ht := add_pos h.δp h.omegaP
  have hy := h.hp
  have hk := sub_pos.mpr h.ok
  have hf := add_pos h.cp h.omegaP
  have hε := add_pos zero_lt_one h.ep
  apply add_lt_add_of_lt_of_le h.oy
  unfold Tstar
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he hk.le,
    mul_pos (sub_pos.mpr h.ky) (mul_pos h.np h.bxPos)]

theorem scaledExtra {b y : ℝ} (hb : 0 < b) (he : S.δ * b ≤ S.n * S.bx)
    (_hy : 0 < y) (hl : S.m * y ≤ S.H * b / S.z * (S.c + S.Ω) * (1 + S.ε))
    (hyc : y ≤ 1 / S.c) :
    1 + S.m * y < S.Xprice / S.V := by
  rw [lt_div_iff₀ h.vp]
  refine lt_of_le_of_lt ?_ (h.extra hb he)
  have hh := mul_le_mul_of_nonneg_left hl h.Tp.le
  have hf : (1 + S.m * y) * S.V ≤ 1 + S.m * y * S.Tstar := by
    have hm := h.mp
    have hc := h.cp
    rw [V]
    rw [le_div_iff₀ hc] at hyc
    field_simp
    linarith only [mul_nonneg hm.le
      (mul_nonneg (sub_nonneg.mpr hyc) (sub_nonneg.mpr h.oneT.le))]
  linarith only [hf, hh]

end Scene.Valid

end
end SPR.N8.Envelope
