import SPR.N8.Envelope.Floor
import SPR.N8.Envelope.Triangle

/-!
# Apply the finite triangle estimates at the early - root lower bound
-/

namespace SPR.N8.Envelope

noncomputable section

namespace Scene.Valid

variable {S : Scene} (h : S.Valid)

include h

theorem floorPos (ht : S.z + 2 * S.D < 8 / 9) : 0 < H₀ S := by
  have hn := h.np
  have hc := h.cp
  have hd := h.dp
  have hz := h.zp
  rw [H₀]
  apply div_pos _ (by positivity)
  have h₁ : S.z < 8 / 9 := by linarith only [hd, ht]
  have h₂ : S.c < 8 / 9 := by unfold c; linarith only [ht, hd]
  unfold n
  linarith only [pow_le_pow_left₀ hz.le h₁.le 2, pow_le_pow_left₀ hc.le h₂.le 2]

theorem lowFirst (hd : (S.n + 1) * S.D < 1) (ht : S.z + 2 * S.D < 8 / 9) :
    3 * S.z * M S * (1 + S.D / S.n) ≤ H₀ S * (4 - H₀ S) * S.c ^ 2 := by
  have hn := h.np
  have hp := sub_pos.mpr (h.ds hd)
  have hc := h.cp
  have ha := (Triangle.bounds h.zp h.dp ht).1
  dsimp only [Triangle.first, Triangle.term, Triangle.K, Triangle.J] at ha
  rw [H₀, M]
  field_simp
  unfold n c
  linarith only [ha]

theorem lowSecond (hd : (S.n + 1) * S.D < 1) (ht : S.z + 2 * S.D < 8 / 9) :
    3 * S.z * M S * (1 + S.D * (S.z + H₀ S)) ≤ H₀ S * (4 - H₀ S) * S.c ^ 2 := by
  have hn := h.np
  have hp := sub_pos.mpr (h.ds hd)
  have hc := h.cp
  have ha := (Triangle.bounds h.zp h.dp ht).2
  dsimp only [Triangle.second, Triangle.term, Triangle.K, Triangle.J] at ha
  rw [H₀, M]
  field_simp
  unfold n c
  linarith only [ha]

end Scene.Valid

end
end SPR.N8.Envelope
