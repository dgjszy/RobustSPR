import SPR.N8.Envelope.Compensate

/-!
# A single admissible slope on both sides of D = z
-/

namespace SPR.N8.Envelope

noncomputable section

namespace Scene.Valid

variable {S : Scene} (h : S.Valid)

include h

def thin (S : Scene) := S.c / (4 * S.z * S.D)

theorem correction (hz : S.z ≤ 1 / 3) (hd : (S.n + 1) * S.D < 1) :
    (4 - S.H) * (S.c * S.δ * (S.c + S.m) + S.Ω * (S.z - S.D) ^ 2) ≤
      3 * S.δ * (S.c + S.m) * (S.c + S.Ω) * (1 + S.ε) := by
  have hc : S.c < 1 := by
    unfold c
    linarith only [h.tiny hd, hz]
  have hs := h.surplus hc
  have h₁ := mul_le_mul_of_nonneg_right (h.compensation hz hd) h.omegaP.le
  have h₂ := mul_lt_mul_of_pos_right hs (mul_pos (mul_pos h.cp h.δp) (add_pos h.cp h.mp))
  have h₃ := mul_pos (mul_pos h.δp (add_pos h.cp h.mp)) (mul_pos h.omegaP h.ep)
  unfold i at h₂
  linarith only [h₁, h₂, h₃]

theorem thinSign : 1 / S.c ≤ thin S := by
  have hp := h.dp
  have hz := h.zp
  rw [thin, div_le_div_iff₀ h.cp (by positivity)]
  unfold c
  linarith only [sq_nonneg (S.z - S.D)]

theorem thinPrice (hz : S.z ≤ 1 / 3) (hd : (S.n + 1) * S.D < 1) : Offered S (thin S) := by
  obtain ⟨b, hb, he, hm⟩ := h.thinGain hz hd
  refine ⟨h.thinSign, le_of_lt ?_⟩
  rw [lt_div_iff₀ h.vp]
  refine lt_of_le_of_lt ?_ (h.extra hb he)
  have hc := h.cp
  have hx := h.zp
  have hp := h.dp
  have ht := h.δp
  have hw := h.omegaP
  have hu := h.mp
  have hf := add_pos_of_pos_of_nonneg (mul_pos (mul_pos hc ht) (add_pos hc hu))
    (mul_nonneg hw.le (sq_nonneg (S.z - S.D)))
  have h₂ := mul_le_mul_of_nonneg_right hm hf.le
  have h₃ := mul_le_mul_of_nonneg_left (h.correction hz hd)
    (mul_pos (mul_pos (mul_pos (show (0:ℝ)<4 by norm_num) hp) h.hp) hb).le
  have h₄ : S.c ^ 2 - 4 * S.z * S.D = (S.z - S.D) ^ 2 := by unfold c;ring
  unfold V thin Tstar
  field_simp
  linarith only [h₂, h₃, congrArg (fun x => S.m * S.Ω * x) h₄]

end Scene.Valid

end
end SPR.N8.Envelope
