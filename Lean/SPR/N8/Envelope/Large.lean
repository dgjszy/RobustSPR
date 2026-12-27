import SPR.N8.Envelope.Slope

/-!
# Sign at the even endpoint when the final gap is large
-/

namespace SPR.N8.Envelope

noncomputable section

namespace Scene.Valid

variable {S : Scene} (h : S.Valid)

include h

omit h in
theorem dc (S : Scene) : S.δ = 1 + S.c := by
  unfold δ c n
  ring

theorem big (hd : 1 ≤ (S.n + 1) * S.D) : 1 / S.c ≤ S.X := by
  have hn := h.np
  have hz := h.zp
  have hc := h.cp
  have he := h.δp
  rw [X, b₀]
  field_simp
  have h₁ : S.z * S.n + S.z + 1 ≤ (S.n + 1) * S.c := by
    unfold c
    linarith only [hd, h.zp]
  have h₂ : S.n ^ 2 ≤ (S.n + 1) * S.c := by
    unfold n at h₁ ⊢
    linarith only [h₁]
  have hr := mul_nonneg (sub_nonneg.mpr h₂)
    (show 0 ≤ (S.n ^ 2 + S.n + 1) * ((S.n + 1) * S.c + S.n ^ 2) -
      S.z * (2 * S.n + 1) * (S.n + 1) by
        unfold n
        ring_nf
        positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (add_pos hn zero_lt_one))
  rw [dc S]
  unfold n at hr ⊢
  linarith only [hr, mul_nonneg (show 0 ≤ (1 + S.z) ^ 2 + (1 + S.z) + 1 by positivity)
    (sq_nonneg ((1 + S.z) * S.z - 1))]

/-- Largest allowed middle gap in the short-distance regime. -/
def M (S : Scene) := S.n * S.D / (1 - S.D)

theorem ds (hd : (S.n + 1) * S.D < 1) : S.D < 1 := by
  linarith only [hd, mul_pos h.np h.dp]

theorem boundM (hd : (S.n + 1) * S.D < 1) : S.m < M S := by
  rw [M, lt_div_iff₀ (sub_pos.mpr (h.ds hd))]
  linarith only [h.distance]

theorem mtM (hd : (S.n + 1) * S.D < 1) : M S < 1 := by
  rw [M, div_lt_one (sub_pos.mpr (h.ds hd))]
  linarith only [hd]

theorem ratioM (hd : (S.n + 1) * S.D < 1) :
    S.z + M S = S.c / (1 - S.D) := by
  have hp := sub_pos.mpr (h.ds hd)
  rw [M]
  field_simp
  unfold c n
  ring

theorem sumM (hd : (S.n + 1) * S.D < 1) :
    S.D * (S.n + M S) = M S := by
  have hp := sub_pos.mpr (h.ds hd)
  rw [M]
  field_simp
  ring

theorem corner (hd : (S.n + 1) * S.D < 1) (hc : 1 ≤ S.c) :
    1 + S.D * (S.z + M S) ≤ S.c ^ 2 / S.z := by
  have hn := h.np
  have hz := h.zp
  have h₁ : 1 < S.z * S.n := by
    have ht := mul_le_mul_of_nonneg_right hc (add_pos hn zero_lt_one).le
    unfold c n at ht
    unfold n at hd ⊢
    linarith only [ht, hd]
  have h₂ : 0 ≤ S.z - 2 * S.z * S.D - S.D ^ 2 := by
    have hp := mul_pos hn (sub_pos.mpr h₁)
    have ht := mul_pos (sub_pos.mpr hd) (show 0 < 2 * S.z * (S.n + 1) + 1 + (S.n + 1) * S.D by
      have hh := h.dp
      positivity)
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (add_pos hn zero_lt_one))
    unfold n at hp ht ⊢
    linarith only [hp, ht]
  have hp := sub_pos.mpr (h.ds hd)
  rw [h.ratioM hd]
  field_simp
  have ht := mul_nonneg (sub_nonneg.mpr hc) h₂
  unfold c at ht ⊢
  linarith only [ht]

end Scene.Valid

end
end SPR.N8.Envelope
