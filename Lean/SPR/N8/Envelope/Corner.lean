import SPR.N8.Envelope.Large

/-!
# The strengthened slope when the translated even root is at least two
-/

namespace SPR.N8.Envelope

noncomputable section

namespace Scene.Valid

variable {S : Scene} (h : S.Valid)

include h

def strong (S : Scene) := S.c / (S.z * (1 + S.D * (S.z + M S)))

theorem strongSign (hd : (S.n + 1) * S.D < 1) (hc : 1 ≤ S.c) :
    1 / S.c ≤ strong S := by
  have hz := h.zp
  have hp := h.cp
  have hm := h.mp.trans (h.boundM hd)
  have ht := h.dp
  rw [strong, div_le_div_iff₀ hp (by positivity)]
  linarith only [(le_div_iff₀ hz).mp (h.corner hd hc)]

theorem strongLower (hd : (S.n + 1) * S.D < 1) (hc : 1 ≤ S.c) :
    S.m * (S.δ / (1 + S.D * (S.z + M S))) < S.H * (S.n * S.bx) := by
  have hm := h.mp.trans (h.boundM hd)
  have hz := h.zp
  have hp := h.dp
  have hn := h.np
  have ht := h.hp
  have he := h.δp
  rcases h.ratioCases with hx|hx
  · have h₁ : 1 ≤ S.z + M S := by
      rw [h.ratioM hd, le_div_iff₀ (sub_pos.mpr (h.ds hd))]
      linarith only [hc, h.dp]
    have h₂ : S.δ / (1 + S.D * (S.z + M S)) < S.n := by
      rw [div_lt_iff₀ (by positivity), δ]
      linarith only [mul_pos hp (sub_pos.mpr (h.no.trans_le (le_mul_of_one_le_right hn.le h₁)))]
    exact mul_lt_mul_of_pos h.mh (h₂.trans hx) h.mp (mul_pos hn h.bxPos)
  · refine lt_trans ?_ (mul_lt_mul_of_pos_left hx ht)
    field_simp
    linarith only [h.mh, mul_pos (mul_pos hp hz) (sub_pos.mpr h.mh),
      mul_pos (mul_pos hp ht) (sub_pos.mpr (h.boundM hd))]

theorem strongSlope (hd : (S.n + 1) * S.D < 1) (hc : 1 ≤ S.c) :
    1 + S.m * strong S < S.Xprice / S.V := by
  have hm := h.mp.trans (h.boundM hd)
  have hh := h.strongLower hd hc
  have hp := h.dp
  have hz := h.zp
  have ht := h.cp
  have hv := h.δp
  have hu := h.mp
  have hn : 0 < strong S := by unfold strong; positivity
  have hy := h.xEstimate (y := S.δ / (1 + S.D * (S.z + M S)))
    (hh.trans (lt_add_of_pos_left _ (mul_pos hz (sub_pos.mpr h.ok)))).le
  have he : S.δ / (1 + S.D * (S.z + M S)) * S.c / (S.z * S.δ) = strong S := by
    unfold strong
    field_simp
  rw [he] at hy
  rw [lt_div_iff₀ h.vp]
  exact (mul_lt_of_lt_one_right (by positivity) h.oneV).trans hy

end Scene.Valid

end
end SPR.N8.Envelope
